import BraunTrees
import Mathlib.Data.Multiset.AddSub

/-!
# Priority queues via Braun trees
Chapter 16 of *Functional Algorithms, Verified!* (2021 draft, pp. 173–175).
The order invariant and shape invariant are separate. A default for an empty
tree is used only by operations whose specification requires a nonempty input.
-/

namespace FunctionalAlgorithms.BraunPriorityQueue

open FunctionalAlgorithms.BinaryTrees
open BinaryTrees.Tree
open FunctionalAlgorithms.BraunTrees (braun braun_height size_zero_iff)
local notation "Tree" => BinaryTrees.Tree
variable {α : Type*} {l r t : Tree α} {x : α}

def empty : Tree α := leaf

def get_min [Inhabited α] : Tree α → α
  | leaf => default
  | node _ a _ => a

def mset_tree : Tree α → Multiset α
  | leaf => 0
  | node l x r => {x} + (mset_tree l + mset_tree r)

def del_left [Inhabited α] : Tree α → α × Tree α
  | leaf => (default, leaf)
  | node leaf x r => (x,r)
  | node (node l a r) x s =>
      let p := del_left (node l a r)
      (p.1, node s x p.2)

variable [LinearOrder α]

def Below (x : α) (t : Tree α) := ∀ y ∈ mset_tree t, x ≤ y

def heap : Tree α → Prop
  | leaf => True
  | node l x r => Below x l ∧ Below x r ∧ heap l ∧ heap r

def invar (t : Tree α) := heap t ∧ braun t

def insert (a : α) : Tree α → Tree α
  | leaf => node leaf a leaf
  | node l x r => if a < x then node (insert x r) a l else node (insert a r) x l

def sift_down : Tree α → α → Tree α → Tree α
  | leaf, a, _ => node leaf a leaf
  | node _ x _, a, leaf =>
      if a ≤ x then node (node leaf x leaf) a leaf else node (node leaf a leaf) x leaf
  | node l x r, a, node p y q =>
      if a ≤ x ∧ a ≤ y then node (node l x r) a (node p y q)
      else if x ≤ y then node (sift_down l a r) x (node p y q)
      else node (node l x r) y (sift_down p a q)
termination_by l _ r => size l + size r
decreasing_by all_goals simp only [size]; omega

def del_min [Inhabited α] : Tree α → Tree α
  | leaf => leaf
  | node leaf _ _ => leaf
  | node (node l x r) _ s =>
      let p := del_left (node l x r)
      sift_down s p.1 p.2

private theorem below_leaf (x : α) : Below x leaf := by simp [Below, mset_tree]

private theorem below_node {a : α} : Below x (node l a r) ↔ x ≤ a ∧ Below x l ∧ Below x r := by
  simp [Below, mset_tree, or_imp, forall_and]

private theorem below_trans {a : α} (h : x ≤ a) (b : Below a t) : Below x t :=
  fun y hy => h.trans (b y hy)

private theorem below_root {a : α} (h : x ≤ a) (b : heap (node l a r)) :
    Below x (node l a r) :=
  below_node.mpr ⟨h, below_trans h b.1, below_trans h b.2.1⟩

theorem empty_spec : invar (empty : Tree α) ∧ mset_tree (empty : Tree α) = 0 :=
  ⟨⟨trivial,trivial⟩, rfl⟩

theorem get_min_spec [Inhabited α] (h : heap t) (ht : t ≠ leaf) :
    get_min t ∈ mset_tree t ∧ Below (get_min t) t := by
  cases t with
  | leaf => contradiction
  | node l x r => exact ⟨by simp [get_min, mset_tree], below_root le_rfl h⟩

/-! ## 16.2 Insertion -/

theorem size_insert (a : α) (t : Tree α) : size (insert a t) = size t + 1 := by
  induction t generalizing a with
  | leaf => rfl
  | node l x r il ir => rw [insert]; split <;> rw [size, size, ir] <;> omega

theorem mset_insert (a : α) (t : Tree α) :
    mset_tree (insert a t) = {a} + mset_tree t := by
  induction t generalizing a with
  | leaf => simp [insert, mset_tree]
  | node l x r il ir =>
    rw [insert]
    split <;> rw [mset_tree, mset_tree, ir] <;> ac_rfl

theorem braun_insert (a : α) (h : braun t) : braun (insert a t) := by
  induction t generalizing a with
  | leaf => simp [insert, braun]
  | node l x r il ir =>
    have := h.1
    rw [insert]
    split <;> rw [braun, size_insert] <;> exact ⟨by omega, ir _ h.2.2, h.2.1⟩

private theorem below_insert {a : α} (hx : x ≤ a) (h : Below x t) : Below x (insert a t) := by
  intro y hy
  rw [mset_insert, Multiset.mem_add, Multiset.mem_singleton] at hy
  rcases hy with rfl | hy
  · exact hx
  · exact h _ hy

theorem heap_insert (a : α) (h : heap t) : heap (insert a t) := by
  induction t generalizing a with
  | leaf => simp [insert, heap, below_leaf]
  | node l x r il ir =>
    rw [insert]
    by_cases ha : a < x
    · rw [if_pos ha]
      exact ⟨below_insert ha.le (below_trans ha.le h.2.1), below_trans ha.le h.1,
        ir _ h.2.2.2, h.2.2.1⟩
    · rw [if_neg ha]
      exact ⟨below_insert (le_of_not_gt ha) h.2.1, h.1, ir _ h.2.2.2, h.2.2.1⟩

/-! ### Extracting the leftmost label -/

section
variable [Inhabited α]

theorem del_left_spec (ht : t ≠ leaf) :
    mset_tree t = {(del_left t).1} + mset_tree (del_left t).2 ∧
    size t = size (del_left t).2 + 1 ∧
    (heap t → heap (del_left t).2) ∧ (braun t → braun (del_left t).2) := by
  induction t using del_left.induct with
  | case1 => contradiction
  | case2 x r =>
    simp [del_left, mset_tree, size, heap, braun]
  | case3 l a r x s ih =>
    obtain ⟨hm,hs,hh,hb⟩ := ih (by simp)
    rw [del_left]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mset_tree, hm, mset_tree]
      ac_rfl
    · rw [size, hs, size]; omega
    · intro h
      refine ⟨h.2.1, ?_, h.2.2.2, hh h.2.2.1⟩
      intro z hz
      apply h.1 z
      rw [hm, Multiset.mem_add]
      exact Or.inr hz
    · intro h
      have := h.1
      exact ⟨by omega, h.2.2, hb h.2.1⟩

end

/-! ### Sifting a displaced label down one path -/

private theorem below_bag {a : α} (ha : x ≤ a) (hl : Below x l) (hr : Below x r)
    (e : mset_tree t = {a} + (mset_tree l + mset_tree r)) : Below x t := by
  intro y hy
  rw [e, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_add] at hy
  rcases hy with rfl | h | h
  · exact ha
  · exact hl _ h
  · exact hr _ h

theorem sift_down_spec (a : α) (h : braun (node l a r)) :
    size (sift_down l a r) = size l + size r + 1 ∧
    braun (sift_down l a r) ∧
    mset_tree (sift_down l a r) = {a} + (mset_tree l + mset_tree r) ∧
    (heap l → heap r → heap (sift_down l a r)) := by
  induction l, a, r using sift_down.induct with
  | case1 a s =>
    have hs := h.1
    rw [size] at hs
    have := (size_zero_iff s).mp (by omega)
    subst s
    simp [sift_down, size, braun, heap, below_leaf, mset_tree]
  | case2 l x r a ha | case3 l x r a ha =>
    have hs := h.1
    simp only [size] at hs
    have hl := (size_zero_iff l).mp (by omega)
    have hr := (size_zero_iff r).mp (by omega)
    subst l r
    rw [sift_down]
    first | rw [if_pos ha] | rw [if_neg ha]
    all_goals simp [size, braun, heap, below_node, below_leaf, mset_tree, add_comm, ha]
    all_goals exact le_of_not_ge ha
  | case4 l x r a p y q ha =>
    rw [sift_down, if_pos ha]
    exact ⟨rfl, h, rfl, fun hl hr => ⟨below_root ha.1 hl, below_root ha.2 hr, hl, hr⟩⟩
  | case5 l x r a p y q ha hx ih =>
    obtain ⟨hs,hb,hm,hh⟩ := ih h.2.1
    rw [sift_down, if_neg ha, if_pos hx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [size, hs, size.eq_2 l x r]
    · rw [braun, hs]
      exact ⟨h.1, hb, h.2.2⟩
    · rw [mset_tree, hm, mset_tree.eq_2 l x r]
      ac_rfl
    · intro hl hr
      have hxa : x ≤ a := le_of_not_gt (fun e => ha ⟨e.le, e.le.trans hx⟩)
      exact ⟨below_bag hxa hl.1 hl.2.1 hm, below_root hx hr,
        hh hl.2.2.1 hl.2.2.2, hr⟩
  | case6 l x r a p y q ha hx ih =>
    obtain ⟨hs,hb,hm,hh⟩ := ih h.2.2
    rw [sift_down, if_neg ha, if_neg hx]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [size, hs, size.eq_2 p y q]
    · rw [braun, hs]
      exact ⟨h.1, h.2.1, hb⟩
    · rw [mset_tree, hm, mset_tree.eq_2 p y q]
      ac_rfl
    · intro hl hr
      have hyx := le_of_not_ge hx
      have hya : y ≤ a := le_of_not_gt (fun e => ha ⟨e.le.trans hyx, e.le⟩)
      exact ⟨below_root hyx hl, below_bag hya hr.1 hr.2.1 hm, hl,
        hh hr.2.2.1 hr.2.2.2⟩

/-! ### Deleting the minimum -/

variable [Inhabited α]

theorem del_min_spec (h : braun t) :
    braun (del_min t) ∧ size (del_min t) = size t - 1 ∧
    (heap t → heap (del_min t)) ∧
    (t ≠ leaf → mset_tree (del_min t) = mset_tree t - {get_min t}) := by
  cases t with
  | leaf => simp [del_min, size, braun, heap]
  | node l x r =>
    have hd := h.1
    cases l with
    | leaf =>
      rw [size] at hd
      have := (size_zero_iff r).mp (by omega)
      subst r
      simp [del_min, size, braun, heap, get_min, mset_tree]
    | node p y q =>
      obtain ⟨hm,hs,hh,hb⟩ := del_left_spec (t := node p y q) (by simp)
      obtain ⟨ss,sb,sm,sh⟩ := sift_down_spec (del_left (node p y q)).1
        (l := r) (r := (del_left (node p y q)).2) ⟨by omega, h.2.2, hb h.2.1⟩
      rw [del_min]
      refine ⟨sb, ?_, ?_, ?_⟩
      · rw [ss, size]; omega
      · intro H
        exact sh H.2.2.2 (hh H.2.2.1)
      · intro _
        rw [sm, mset_tree, hm, get_min, add_tsub_cancel_left]
        ac_rfl

/-! ### Cost in visited nodes
Each branch decision has constant cost in the chapter's model. -/

def Tinsert : Tree α → ℕ
  | leaf => 1
  | node _ _ r => 1 + Tinsert r

def Tdel_left : Tree α → ℕ
  | leaf => 0
  | node l _ _ => 1 + Tdel_left l

def Tsift : Tree α → α → Tree α → ℕ
  | leaf, _, _ => 1
  | node _ _ _, _, leaf => 1
  | node l x r, a, node p y q =>
    if a ≤ x ∧ a ≤ y then 1
    else if x ≤ y then 1 + Tsift l a r else 1 + Tsift p a q
termination_by l _ r => size l + size r
decreasing_by all_goals simp only [size]; omega

def Tdel_min : Tree α → ℕ
  | leaf => 1
  | node leaf _ _ => 1
  | node (node l x r) _ s =>
      let p := del_left (node l x r)
      1 + Tdel_left (node l x r) + Tsift s p.1 p.2

omit [Inhabited α] [LinearOrder α] in
theorem spine_bounds (t : Tree α) :
    Tinsert t ≤ height t + 1 ∧ Tdel_left t ≤ height t := by
  induction t with
  | leaf => exact ⟨le_rfl, le_rfl⟩
  | node l a r il ir => rw [Tinsert, Tdel_left, height]; omega

omit [Inhabited α] in
theorem Tsift_bound (l : Tree α) (a : α) (r : Tree α) :
    Tsift l a r ≤ max (height l) (height r) + 1 := by
  induction l, a, r using Tsift.induct <;> rw [Tsift] <;> simp only [height] at *
  all_goals first | omega | split_ifs; omega

omit [Inhabited α] [LinearOrder α] in
theorem Tinsert_bound (h : braun t) : Tinsert t ≤ Nat.clog 2 (size t + 1) + 1 := by
  rw [← size1_eq, ← braun_height h]
  exact (spine_bounds t).1

theorem Tdel_min_bound (h : braun t) :
    Tdel_min t ≤ 2 * Nat.clog 2 (size t + 1) + 2 := by
  rw [← size1_eq, ← braun_height h]
  match t with
  | leaf | node leaf _ _ => rw [Tdel_min]; omega
  | node (node l x r) a s =>
    let u := node l x r
    obtain ⟨_,hs,_,hb⟩ := del_left_spec (t := u) (by simp [u])
    have hd : height (del_left u).2 ≤ height u := by
      rw [braun_height (hb h.2.1), braun_height h.2.1, size1_eq, size1_eq]
      exact Nat.clog_mono_right _ (by unfold u at *; omega)
    have h₁ := (spine_bounds u).2
    have h₂ := Tsift_bound s (del_left u).1 (del_left u).2
    rw [Tdel_min, height]
    change 1 + Tdel_left u + Tsift s (del_left u).1 (del_left u).2 ≤
      2 * (max (height u) (height s) + 1) + 2
    omega

end FunctionalAlgorithms.BraunPriorityQueue
