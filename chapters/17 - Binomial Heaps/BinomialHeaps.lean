import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Choose.Basic

/-!
# Chapter 17. Binomial heaps

*Functional Algorithms, Verified!* (April 4, 2021), pp. 177–185 and Appendix B.5.
Ranks are stored explicitly. Operations on nonempty heaps use a separate
head argument internally, so no default value is required for the keys.
-/

namespace FunctionalAlgorithms.BinomialHeaps

inductive Tree (α : Type*) where
  | Node (rank : ℕ) (key : α) (children : List (Tree α))

open Tree
variable {α : Type*}

abbrev Heap (α : Type*) := List (Tree α)

@[simp] def rank : Tree α → ℕ | Node r _ _ => r
@[simp] def root : Tree α → α | Node _ a _ => a
@[simp] def children : Tree α → Heap α | Node _ _ ts => ts

def invar_btree : Tree α → Prop
  | Node r _ ts => (∀ t ∈ ts, invar_btree t) ∧ ts.map rank = (List.range r).reverse

def invar_otree [LinearOrder α] : Tree α → Prop
  | Node _ x ts => ∀ t ∈ ts, invar_otree t ∧ x ≤ root t

def invar_tree [LinearOrder α] (t : Tree α) := invar_btree t ∧ invar_otree t

def invar [LinearOrder α] (ts : Heap α) :=
  (∀ t ∈ ts, invar_tree t) ∧ (ts.map rank).Pairwise (· < ·)

/-! ## 17.1. Exact tree size and logarithmic heap length -/

def mset_tree : Tree α → Multiset α
  | Node _ a ts => {a} + (ts.map mset_tree).sum

def mset_heap (ts : Heap α) : Multiset α := (ts.map mset_tree).sum

@[simp] theorem mset_heap_nil : mset_heap ([] : Heap α) = 0 := rfl
@[simp] theorem mset_heap_cons (t : Tree α) (ts : Heap α) :
    mset_heap (t :: ts) = mset_tree t + mset_heap ts := by simp [mset_heap]

theorem mset_tree_node (r : ℕ) (a : α) (ts : Heap α) :
    mset_tree (Node r a ts) = {a} + mset_heap ts := by rw [mset_tree]; rfl

theorem mset_tree_decomp (t : Tree α) :
    mset_tree t = {root t} + mset_heap (children t) := by
  cases t; exact mset_tree_node _ _ _

theorem card_heap (ts : Heap α) :
    (mset_heap ts).card = (ts.map fun t => (mset_tree t).card).sum := by
  induction ts <;> simp_all

theorem sum_powers (r : ℕ) :
    1 + ((List.range r).map (fun i => 2 ^ i : ℕ → ℕ)).sum = 2 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Nat.pow_succ]
    simp only [List.map_singleton, List.sum_singleton]
    omega

theorem tree_size (t : Tree α) (h : invar_btree t) :
    (mset_tree t).card = 2 ^ rank t := by
  induction t using invar_btree.induct with
  | case1 r x ts ih =>
    rw [invar_btree] at h
    rw [mset_tree_node, Multiset.card_add, Multiset.card_singleton, card_heap]
    have e : (ts.map fun t => (mset_tree t).card) = (ts.map rank).map (fun i => 2 ^ i) := by
      rw [List.map_map]; exact List.map_congr_left fun t ht => ih t ht (h.1 t ht)
    rw [e, h.2, List.map_reverse, List.sum_reverse, sum_powers, rank]

theorem invar_cons [LinearOrder α] (t : Tree α) (ts : Heap α) :
    invar (t :: ts) ↔ invar_tree t ∧ invar ts ∧ ∀ u ∈ ts, rank t < rank u := by
  simp only [invar, List.forall_mem_cons, List.map_cons, List.pairwise_cons, List.forall_mem_map]
  tauto

theorem heap_floor [LinearOrder α] (ts : Heap α) (h : invar ts) (k : ℕ)
    (lo : ∀ t ∈ ts, k ≤ rank t) : 2 ^ (k + ts.length) ≤ (mset_heap ts).card + 2 ^ k := by
  induction ts generalizing k with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨ht, hs, hb⟩ := (invar_cons t ts).mp h
    have hk := lo t List.mem_cons_self
    specialize ih hs (k+1) (fun u hu => Nat.lt_of_le_of_lt hk (hb u hu))
    rw [mset_heap_cons, Multiset.card_add, tree_size t ht.1, List.length_cons,
      show k + (ts.length+1) = k+1+ts.length by omega]
    rw [Nat.pow_succ] at ih
    have := Nat.pow_le_pow_right (by decide : 2 > 0) hk
    omega

theorem heap_length [LinearOrder α] (ts : Heap α) (h : invar ts) :
    ts.length ≤ Nat.log 2 ((mset_heap ts).card + 1) := by
  apply Nat.le_log_of_pow_le (by decide)
  simpa using heap_floor ts h 0 (fun _ _ => Nat.zero_le _)

theorem invar_empty [LinearOrder α] : invar ([] : Heap α) := by simp [invar]

theorem mset_heap_empty_iff (ts : Heap α) : mset_heap ts = 0 ↔ ts = [] := by
  cases ts with
  | nil => simp
  | cons t ts =>
    rw [← Multiset.card_eq_zero, mset_heap_cons, mset_tree_decomp]
    simp

/-! ## 17.2–17.3. Carry propagation shared with Exercise 17.2

In a heap a digit is a tree. For sparse binary numbers it is simply a bit
position. Both implementations have exactly the same control flow.
-/

structure Carry (σ : Type*) where
  rk : σ → ℕ
  combine : σ → σ → σ
  next : ∀ x y, rk (combine x y) = rk x + 1

namespace Carry

variable {σ : Type*} (s : Carry σ)

def valid (p : σ → Prop) (xs : List σ) := (∀ x ∈ xs, p x) ∧ (xs.map s.rk).Pairwise (· < ·)
def lower (k : ℕ) (xs : List σ) := ∀ x ∈ xs, k ≤ s.rk x

theorem lower_cons (k : ℕ) (x : σ) (xs : List σ) :
    s.lower k (x :: xs) ↔ k ≤ s.rk x ∧ s.lower k xs := List.forall_mem_cons

theorem valid_cons (p : σ → Prop) (x : σ) (xs : List σ) :
    s.valid p (x :: xs) ↔ p x ∧ s.valid p xs ∧ s.lower (s.rk x + 1) xs := by
  simp only [valid, lower, List.forall_mem_cons, List.map_cons, List.pairwise_cons,
    List.forall_mem_map, Nat.succ_le_iff]
  tauto

def push (x : σ) : List σ → List σ
  | [] => [x]
  | y :: ys => if s.rk x < s.rk y then x :: y :: ys else push (s.combine x y) ys

def merge : List σ → List σ → List σ
  | xs, [] => xs
  | [], ys => ys
  | x :: xs, y :: ys =>
    if s.rk x < s.rk y then x :: merge xs (y :: ys)
    else if s.rk y < s.rk x then y :: merge (x :: xs) ys
    else s.push (s.combine x y) (merge xs ys)
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals (simp <;> omega)

theorem push_lower (k : ℕ) (x : σ) (xs : List σ) (hx : k ≤ s.rk x)
    (hs : s.lower k xs) : s.lower k (s.push x xs) := by
  induction xs generalizing x with
  | nil => simp [push, lower, hx]
  | cons y ys ih =>
    rw [push]
    split
    · exact (s.lower_cons _ _ _).mpr ⟨hx, hs⟩
    · exact ih _ (by rw [s.next]; omega) ((s.lower_cons _ _ _).mp hs).2

theorem merge_lower (k : ℕ) (xs ys : List σ) (hx : s.lower k xs) (hy : s.lower k ys) :
    s.lower k (s.merge xs ys) := by
  induction xs, ys using merge.induct s with
  | case1 => rw [merge]; exact hx
  | case2 => rw [merge] <;> assumption
  | case3 x xs y ys h ih =>
    rw [merge, if_pos h]
    rw [lower_cons] at hx ⊢
    exact ⟨hx.1, ih hx.2 hy⟩
  | case4 x xs y ys h g ih =>
    rw [merge, if_neg h, if_pos g]
    rw [lower_cons] at hy ⊢
    exact ⟨hy.1, ih hx hy.2⟩
  | case5 x xs y ys h g ih =>
    rw [merge, if_neg h, if_neg g]
    rw [lower_cons] at hx hy
    exact s.push_lower k _ _ (by rw [s.next]; omega) (ih hx.2 hy.2)

variable {p : σ → Prop}
variable (closed : ∀ x y, p x → p y → s.rk x = s.rk y → p (s.combine x y))
include closed

theorem push_valid (x : σ) (xs : List σ) (hx : p x) (hs : s.valid p xs)
    (hl : s.lower (s.rk x) xs) : s.valid p (s.push x xs) := by
  induction xs generalizing x with
  | nil => simp [push, valid, hx]
  | cons y ys ih =>
    obtain ⟨cy, cs, ly⟩ := (s.valid_cons _ _ _).mp hs
    rw [push]
    split
    next h =>
      apply (s.valid_cons _ _ _).mpr
      exact ⟨hx, hs, (s.lower_cons _ _ _).mpr ⟨h, fun z hz => (Nat.le_succ_of_le h).trans (ly z hz)⟩⟩
    next h =>
      have e := le_antisymm ((s.lower_cons _ _ _).mp hl).1 (le_of_not_gt h)
      exact ih _ (closed x y hx cy e) cs (by rw [s.next, e]; exact ly)

theorem merge_valid (xs ys : List σ) (hx : s.valid p xs) (hy : s.valid p ys) :
    s.valid p (s.merge xs ys) := by
  induction xs, ys using merge.induct s with
  | case1 => rw [merge]; exact hx
  | case2 => rw [merge] <;> assumption
  | case3 x xs y ys h ih =>
    obtain ⟨cx, cs, lx⟩ := (s.valid_cons _ _ _).mp hx
    have ly := ((s.valid_cons _ _ _).mp hy).2.2
    rw [merge, if_pos h, valid_cons]
    exact ⟨cx, ih cs hy, s.merge_lower _ _ _ lx ((s.lower_cons _ _ _).mpr
      ⟨h, fun z hz => (Nat.le_succ_of_le h).trans (ly z hz)⟩)⟩
  | case4 x xs y ys h g ih =>
    obtain ⟨cy, cs, ly⟩ := (s.valid_cons _ _ _).mp hy
    have lx := ((s.valid_cons _ _ _).mp hx).2.2
    rw [merge, if_neg h, if_pos g, valid_cons]
    exact ⟨cy, ih hx cs, s.merge_lower _ _ _ ((s.lower_cons _ _ _).mpr
      ⟨g, fun z hz => (Nat.le_succ_of_le g).trans (lx z hz)⟩) ly⟩
  | case5 x xs y ys h g ih =>
    obtain ⟨cx, cs, lx⟩ := (s.valid_cons _ _ _).mp hx
    obtain ⟨cy, ct, ly⟩ := (s.valid_cons _ _ _).mp hy
    have e : s.rk x = s.rk y := by omega
    rw [merge, if_neg h, if_neg g]
    apply s.push_valid closed _ _ (closed _ _ cx cy e) (ih cs ct)
    rw [s.next]
    exact s.merge_lower _ _ _ lx (e.symm ▸ ly)

omit closed

/-- Each nontrivial carry performs one constant-time link. -/
def Tpush (x : σ) : List σ → ℕ
  | [] => 1
  | y :: ys => if s.rk x < s.rk y then 1 else 1 + Tpush (s.combine x y) ys

def Tmerge : List σ → List σ → ℕ
  | _, [] => 1
  | [], _ => 1
  | x :: xs, y :: ys =>
    1 + (if s.rk x < s.rk y then Tmerge xs (y :: ys)
    else if s.rk y < s.rk x then Tmerge (x :: xs) ys
    else s.Tpush (s.combine x y) (s.merge xs ys) + Tmerge xs ys)
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals (simp <;> omega)

theorem Tpush_exact (x : σ) (xs : List σ) : s.Tpush x xs + (s.push x xs).length = 2 + xs.length := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [Tpush, push]
    specialize ih (s.combine x y)
    split <;> simp only [List.length_cons] <;> omega

theorem Tpush_bound (x : σ) (xs : List σ) : s.Tpush x xs ≤ xs.length + 1 := by
  induction xs generalizing x with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [Tpush, List.length_cons]
    specialize ih (s.combine x y)
    split <;> omega

theorem Tmerge_potential (xs ys : List σ) :
    (s.merge xs ys).length + s.Tmerge xs ys ≤ 2 * (xs.length + ys.length) + 1 := by
  induction xs, ys using merge.induct s with
  | case1 => rw [merge, Tmerge]; omega
  | case2 y hy => rw [merge, Tmerge] <;> first | assumption | omega
  | case3 x xs y ys h ih =>
    rw [merge, Tmerge, if_pos h, if_pos h]
    simp only [List.length_cons] at *
    omega
  | case4 x xs y ys h g ih =>
    rw [merge, Tmerge, if_neg h, if_neg h, if_pos g, if_pos g]
    simp only [List.length_cons] at *
    omega
  | case5 x xs y ys h g ih =>
    rw [merge, Tmerge, if_neg h, if_neg h, if_neg g, if_neg g]
    have := s.Tpush_exact (s.combine x y) (s.merge xs ys)
    simp only [List.length_cons]
    omega

end Carry

/-! ### Tree linking and priority queue operations -/

variable [LinearOrder α]

def link (t u : Tree α) :=
  if root t ≤ root u then Node (rank t + 1) (root t) (u :: children t)
  else Node (rank t + 1) (root u) (t :: children u)

theorem rank_link (t u : Tree α) : rank (link t u) = rank t + 1 := by
  unfold link; split <;> rfl

theorem invar_link (t u : Tree α) (ht : invar_tree t) (hu : invar_tree u)
    (e : rank t = rank u) : invar_tree (link t u) := by
  cases t with
  | Node r x xs =>
    cases u with
    | Node s y ys =>
      change r = s at e
      subst s
      unfold link
      split
      · simp [invar_tree, invar_btree, invar_otree, List.range_succ] at *
        grind
      · simp [invar_tree, invar_btree, invar_otree, List.range_succ] at *
        have : y ≤ x := le_of_lt (by assumption)
        grind

theorem mset_link (t u : Tree α) : mset_tree (link t u) = mset_tree t + mset_tree u := by
  unfold link
  split
  · rw [mset_tree_node, mset_heap_cons, mset_tree_decomp t]; ac_rfl
  · rw [mset_tree_node, mset_heap_cons, mset_tree_decomp u]; ac_rfl

def heapCarry : Carry (Tree α) := ⟨rank, link, rank_link⟩

abbrev ins_tree (t : Tree α) (ts : Heap α) := heapCarry.push t ts
abbrev merge (ts us : Heap α) := heapCarry.merge ts us
def insert (x : α) (ts : Heap α) := ins_tree (Node 0 x []) ts

theorem invar_ins_tree (t : Tree α) (ts : Heap α) (ht : invar_tree t) (hs : invar ts)
    (hl : ∀ u ∈ ts, rank t ≤ rank u) : invar (ins_tree t ts) :=
  heapCarry.push_valid invar_link t ts ht hs hl

theorem mset_ins_tree (t : Tree α) (ts : Heap α) :
    mset_heap (ins_tree t ts) = mset_tree t + mset_heap ts := by
  unfold ins_tree
  induction ts generalizing t with
  | nil => simp [Carry.push]
  | cons u us ih =>
    rw [Carry.push]
    split
    · rw [mset_heap_cons]
    · rw [ih, mset_heap_cons]
      change mset_tree (link t u) + _ = _
      rw [mset_link, add_assoc]

theorem invar_insert (x : α) (ts : Heap α) (h : invar ts) : invar (insert x ts) :=
  invar_ins_tree _ _ (by simp [invar_tree, invar_btree, invar_otree]) h
    (fun _ _ => Nat.zero_le _)

theorem mset_insert (x : α) (ts : Heap α) :
    mset_heap (insert x ts) = {x} + mset_heap ts := by
  rw [insert, mset_ins_tree, mset_tree_node, mset_heap_nil, add_zero]

theorem invar_merge (ts us : Heap α) (ht : invar ts) (hu : invar us) :
    invar (merge ts us) := heapCarry.merge_valid invar_link ts us ht hu

theorem mset_merge (ts us : Heap α) :
    mset_heap (merge ts us) = mset_heap ts + mset_heap us := by
  unfold merge
  induction ts, us using Carry.merge.induct (heapCarry (α := α)) with
  | case1 => rw [Carry.merge]; simp
  | case2 => rw [Carry.merge] <;> first | assumption | simp
  | case3 t ts u us h ih =>
    rw [Carry.merge, if_pos h, mset_heap_cons, ih, mset_heap_cons t ts, add_assoc]
  | case4 t ts u us h g ih =>
    rw [Carry.merge, if_neg h, if_pos g, mset_heap_cons, ih, mset_heap_cons u us]
    ac_rfl
  | case5 t ts u us h g ih =>
    rw [Carry.merge, if_neg h, if_neg g]
    change mset_heap (ins_tree (link t u) _) = _
    rw [mset_ins_tree, mset_link, ih, mset_heap_cons, mset_heap_cons]
    ac_rfl

/-! ### 17.2.4–17.2.5. Minimum and deletion -/

def minRoot (t : Tree α) : Heap α → α
  | [] => root t
  | u :: us => min (root t) (minRoot u us)

def pick (t : Tree α) : Heap α → Tree α × Heap α
  | [] => (t, [])
  | u :: us =>
    let q := pick u us
    if root t ≤ root q.1 then (t, u :: us) else (q.1, t :: q.2)

def get_min (ts : Heap α) (h : ts ≠ []) : α :=
  match ts with
  | [] => False.elim (h rfl)
  | t :: ts => minRoot t ts

def get_min_rest (ts : Heap α) (h : ts ≠ []) : Tree α × Heap α :=
  match ts with
  | [] => False.elim (h rfl)
  | t :: ts => pick t ts

def del_min : Heap α → Heap α
  | [] => []
  | t :: ts =>
    let q := pick t ts
    merge (children q.1).reverse q.2

theorem pick_spec (t : Tree α) (ts : Heap α) :
    let q := pick t ts
    q.1 ∈ t :: ts ∧ q.2.Sublist (t :: ts) ∧
    mset_heap (t :: ts) = mset_tree q.1 + mset_heap q.2 ∧ root q.1 = minRoot t ts := by
  induction ts generalizing t with
  | nil => simp [pick, minRoot]
  | cons u us ih =>
    obtain ⟨hm, hs, he, hr⟩ := ih u
    simp only [pick, minRoot]
    split
    next h =>
      rw [hr] at h
      exact ⟨List.mem_cons_self, List.sublist_cons_self _ _, mset_heap_cons _ _,
        (min_eq_left h).symm⟩
    next h =>
      rw [hr] at h
      refine ⟨List.mem_cons_of_mem _ hm, hs.cons₂ t, ?_, hr.trans (min_eq_right (le_of_not_ge h)).symm⟩
      rw [mset_heap_cons, he, mset_heap_cons]
      ac_rfl

theorem get_min_rest_spec (ts : Heap α) (hne : ts ≠ []) (hs : invar ts) :
    let q := get_min_rest ts hne
    invar_tree q.1 ∧ invar q.2 ∧ root q.1 = get_min ts hne := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    obtain ⟨hm, hl, _, hr⟩ := pick_spec t ts
    exact ⟨hs.1 _ hm, ⟨fun u hu => hs.1 u (hl.subset hu), hs.2.sublist (hl.map rank)⟩, hr⟩

omit [LinearOrder α] in
theorem mem_heap (x : α) (ts : Heap α) :
    x ∈ mset_heap ts ↔ ∃ t ∈ ts, x ∈ mset_tree t := by
  induction ts <;> simp_all

theorem root_min (t : Tree α) (h : invar_otree t) (x : α) (hx : x ∈ mset_tree t) :
    root t ≤ x := by
  induction t using invar_otree.induct with
  | case1 r a ts ih =>
    rw [invar_otree] at h
    rw [mset_tree_node, Multiset.mem_add, Multiset.mem_singleton, mem_heap] at hx
    rcases hx with rfl | ⟨u, hu, hx⟩
    · exact le_rfl
    · exact (h u hu).2.trans (ih u hu (h u hu).1 hx)

/-- Characterization of the multiset minimum by membership and leastness. -/
theorem get_min_correct (ts : Heap α) (hne : ts ≠ []) (h : invar ts) :
    get_min ts hne ∈ mset_heap ts ∧ ∀ x ∈ mset_heap ts, get_min ts hne ≤ x := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    change minRoot t ts ∈ _ ∧ ∀ x ∈ _, minRoot t ts ≤ x
    constructor
    · obtain ⟨hm, _, _, hr⟩ := pick_spec t ts
      rw [← hr, mem_heap]
      exact ⟨_, hm, by rw [mset_tree_decomp]; simp⟩
    · clear hne
      induction ts generalizing t with
      | nil =>
        simpa [minRoot] using root_min t (h.1 t List.mem_cons_self).2
      | cons u us ih =>
        intro x hx
        have hv := ((invar_cons _ _).mp h).2.1
        rw [minRoot]
        rw [mset_heap_cons, Multiset.mem_add] at hx
        rcases hx with ht | hu
        · exact (min_le_left _ _).trans (root_min t (h.1 t List.mem_cons_self).2 x ht)
        · exact (min_le_right _ _).trans (ih u hv x hu)

theorem invar_children (t : Tree α) (ht : invar_tree t) :
    invar (children t).reverse := by
  cases t with
  | Node r x ts =>
    obtain ⟨hb, ho⟩ := ht
    rw [invar_btree] at hb
    rw [invar_otree] at ho
    rw [children, invar, List.map_reverse, hb.2, List.reverse_reverse]
    exact ⟨fun u hu => ⟨hb.1 u (List.mem_reverse.mp hu),
      (ho u (List.mem_reverse.mp hu)).1⟩, List.pairwise_lt_range⟩

theorem invar_del_min (ts : Heap α) (h : invar ts) : invar (del_min ts) := by
  cases ts with
  | nil => exact invar_empty
  | cons t ts =>
    obtain ⟨ht, hs, _⟩ := get_min_rest_spec (t :: ts) (by simp) h
    exact invar_merge _ _ (invar_children _ ht) hs

theorem mset_del_min (ts : Heap α) (hne : ts ≠ []) :
    mset_heap ts = mset_heap (del_min ts) + {get_min ts hne} := by
  cases ts with
  | nil => contradiction
  | cons t ts =>
    obtain ⟨_, _, he, hr⟩ := pick_spec t ts
    rw [he, mset_tree_decomp, hr, del_min, get_min]
    rw [mset_merge]
    have rev (xs : Heap α) : mset_heap xs.reverse = mset_heap xs := by
      rw [mset_heap, mset_heap, List.map_reverse, List.sum_reverse]
    rw [rev, add_comm {minRoot t ts}, add_right_comm]

/-! ## 17.3. Time bounds for the functions in Appendix B.5 -/

def Tlink (_ _ : Tree α) : ℕ := 1
abbrev Tins_tree (t : Tree α) (ts : Heap α) := heapCarry.Tpush t ts
def Tinsert (x : α) (ts : Heap α) := Tins_tree (Node 0 x []) ts + 1
abbrev Tmerge (ts us : Heap α) := heapCarry.Tmerge ts us
def Tget_min : Heap α → ℕ
  | [] => 0
  | [_] => 1
  | _ :: u :: us => 1 + Tget_min (u :: us)
abbrev Tget_min_rest (ts : Heap α) := Tget_min ts
def Trev (ts : Heap α) := ts.length + 1
def Tdel_min : Heap α → ℕ
  | [] => 1
  | t :: ts =>
    let q := pick t ts
    Tget_min_rest (t :: ts) + (Trev (children q.1) +
      Tmerge (children q.1).reverse q.2) + 1

theorem Tins_tree_bound (t : Tree α) (ts : Heap α) :
    Tins_tree t ts ≤ ts.length + 1 := heapCarry.Tpush_bound t ts

theorem Tins_tree_exact (t : Tree α) (ts : Heap α) :
    Tins_tree t ts + (ins_tree t ts).length = 2 + ts.length :=
  heapCarry.Tpush_exact t ts

theorem Tinsert_bound (x : α) (ts : Heap α) (h : invar ts) :
    Tinsert x ts ≤ Nat.log 2 ((mset_heap ts).card + 1) + 2 := by
  unfold Tinsert
  have := Tins_tree_bound (Node 0 x []) ts
  have := heap_length ts h
  omega

theorem Tmerge_potential (ts us : Heap α) :
    (merge ts us).length + Tmerge ts us ≤ 2 * (ts.length + us.length) + 1 :=
  heapCarry.Tmerge_potential ts us

theorem Tmerge_bound (ts us : Heap α) (ht : invar ts) (hu : invar us) :
    Tmerge ts us ≤ 4 * Nat.log 2 ((mset_heap ts).card + (mset_heap us).card + 1) + 1 := by
  have lt := heap_length ts ht
  have lu := heap_length us hu
  have le1 := Nat.log_mono_right (b := 2)
    (show (mset_heap ts).card + 1 ≤ (mset_heap ts).card + (mset_heap us).card + 1 by omega)
  have le2 := Nat.log_mono_right (b := 2)
    (show (mset_heap us).card + 1 ≤ (mset_heap ts).card + (mset_heap us).card + 1 by omega)
  have := Tmerge_potential ts us
  omega

omit [LinearOrder α] in
theorem Tget_min_exact (ts : Heap α) : Tget_min ts = ts.length := by
  induction ts using Tget_min.induct <;> simp_all [Tget_min, Nat.add_comm]

theorem Tget_min_bound (ts : Heap α) (h : invar ts) :
    Tget_min ts ≤ Nat.log 2 ((mset_heap ts).card + 1) := by
  rw [Tget_min_exact]; exact heap_length _ h

theorem Tdel_min_bound (ts : Heap α) (h : invar ts) :
    Tdel_min ts ≤ 6 * Nat.log 2 ((mset_heap ts).card + 1) + 3 := by
  cases ts with
  | nil => simp [Tdel_min]
  | cons t ts =>
    let q := pick t ts
    let cs := (children q.1).reverse
    obtain ⟨ht, hs, _⟩ := get_min_rest_spec (t :: ts) (by simp) h
    change invar_tree q.1 at ht
    change invar q.2 at hs
    have hc : invar cs := invar_children q.1 ht
    have hh := heap_length cs hc
    have hm := Tmerge_bound cs q.2 hc hs
    have hg := Tget_min_bound (t :: ts) h
    have e := mset_del_min (t :: ts) (by simp)
    change mset_heap (t :: ts) = mset_heap (merge cs q.2) + _ at e
    have he := congrArg Multiset.card e
    rw [mset_merge, Multiset.card_add, Multiset.card_add, Multiset.card_singleton] at he
    have h1 := Nat.log_mono_right (b := 2)
      (show (mset_heap cs).card + 1 ≤ (mset_heap (t :: ts)).card + 1 by omega)
    have h2 := Nat.log_mono_right (b := 2)
      (show (mset_heap cs).card + (mset_heap q.2).card + 1 ≤ (mset_heap (t :: ts)).card + 1
        by omega)
    have heq : cs.length = (children q.1).length := List.length_reverse
    change Tget_min (t :: ts) + ((children q.1).length + 1 + Tmerge cs q.2) + 1 ≤ _
    omega

/-! ## 17.4. Exercise 17.1. Nodes at a specified depth -/

def nol : ℕ → Tree α → ℕ
  | 0, _ => 1
  | l + 1, Node _ _ ts => (ts.map (nol l)).sum

theorem hockey_stick (l r : ℕ) :
    ((List.range r).map (fun i => Nat.choose i l)).sum = Nat.choose r (l + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Nat.choose_succ_succ]
    simp [Nat.add_comm]

omit [LinearOrder α] in
theorem nodes_at_level (l : ℕ) (t : Tree α) (h : invar_btree t) :
    nol l t = Nat.choose (rank t) l := by
  induction l generalizing t with
  | zero => simp [nol]
  | succ l ih =>
    cases t with
    | Node r x ts =>
      rw [invar_btree] at h
      have e : ts.map (nol l) = (ts.map rank).map (fun i => Nat.choose i l) := by
        rw [List.map_map]; exact List.map_congr_left fun u hu => ih u (h.1 u hu)
      rw [nol, e, h.2, List.map_reverse, List.sum_reverse, hockey_stick, rank]

/-! ### Exercise 17.2. Sparse binary addition -/

namespace Sparse

def bits : Carry ℕ := ⟨id, fun i _ => i + 1, fun _ _ => rfl⟩

def invar (xs : List ℕ) : Prop := xs.Pairwise (· < ·)
instance (xs : List ℕ) : Decidable (invar xs) := by unfold invar; infer_instance

def num_of (xs : List ℕ) : ℕ := (xs.map (fun i => 2 ^ i)).sum

def add (xs ys : List ℕ) := bits.merge xs ys
def Tadd (xs ys : List ℕ) := bits.Tmerge xs ys

theorem example_bits : num_of [1,3,4] = 26 := rfl

theorem valid_iff (xs : List ℕ) : bits.valid (fun _ => True) xs ↔ invar xs := by
  simp [Carry.valid, bits, invar]

theorem invar_add (xs ys : List ℕ) (hx : invar xs) (hy : invar ys) :
    invar (add xs ys) :=
  (valid_iff _).mp (bits.merge_valid (fun _ _ _ _ _ => trivial) xs ys
    ((valid_iff _).mpr hx) ((valid_iff _).mpr hy))

theorem num_cons (x : ℕ) (xs : List ℕ) : num_of (x :: xs) = 2 ^ x + num_of xs := by
  simp [num_of]

theorem num_push (x : ℕ) (xs : List ℕ) (hs : invar xs) (hl : bits.lower x xs) :
    num_of (bits.push x xs) = 2 ^ x + num_of xs := by
  induction xs generalizing x with
  | nil => rw [Carry.push, num_cons]
  | cons y ys ih =>
    rw [Carry.push]
    split
    · rw [num_cons]
    next h =>
      have e : x = y := le_antisymm ((bits.lower_cons _ _ _).mp hl).1 (le_of_not_gt h)
      subst y
      obtain ⟨hb, hv⟩ := List.pairwise_cons.mp hs
      change num_of (bits.push (x + 1) ys) = _
      rw [ih _ hv hb, num_cons, Nat.pow_succ]
      omega

theorem num_add (xs ys : List ℕ) (hx : invar xs) (hy : invar ys) :
    num_of (add xs ys) = num_of xs + num_of ys := by
  unfold add
  induction xs, ys using Carry.merge.induct bits with
  | case1 => rw [Carry.merge]; simp [num_of]
  | case2 => rw [Carry.merge] <;> first | assumption | simp [num_of]
  | case3 x xs y ys h ih =>
    rw [Carry.merge, if_pos h, num_cons, ih (List.pairwise_cons.mp hx).2 hy, num_cons x xs,
      Nat.add_assoc]
  | case4 x xs y ys h g ih =>
    rw [Carry.merge, if_neg h, if_pos g, num_cons, ih hx (List.pairwise_cons.mp hy).2,
      num_cons y ys]
    omega
  | case5 x xs y ys h g ih =>
    obtain ⟨lx, vx⟩ := List.pairwise_cons.mp hx
    obtain ⟨ly, vy⟩ := List.pairwise_cons.mp hy
    have e : x = y := le_antisymm (le_of_not_gt g) (le_of_not_gt h)
    subst y
    rw [Carry.merge, if_neg h, if_neg g]
    change num_of (bits.push (x + 1) (bits.merge xs ys)) = _
    rw [num_push (x + 1) (bits.merge xs ys) (invar_add _ _ vx vy) (bits.merge_lower _ _ _ lx ly), ih vx vy,
      num_cons x xs, num_cons x ys, Nat.pow_succ]
    omega

theorem Tadd_linear (xs ys : List ℕ) : Tadd xs ys ≤ 2 * (xs.length + ys.length) + 1 :=
  (Nat.le_add_left _ _).trans (bits.Tmerge_potential xs ys)

end Sparse

end FunctionalAlgorithms.BinomialHeaps
