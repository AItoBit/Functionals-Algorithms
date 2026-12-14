import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Functional Algorithms, Verified! — Chapter 22, Skew Heaps

April 4, 2021 draft, pp. 233–235 and Appendix B.8. Potential is a count.
All subtractions of potential take place after casting to the integers or reals.
-/

namespace FunctionalAlgorithms.SkewHeaps

variable {α : Type*}

inductive Tree (α : Type*) where
  | leaf
  | N (l : Tree α) (a : α) (r : Tree α)
  deriving Repr

open Tree

def size : Tree α → ℕ
  | leaf => 0
  | N l _ r => size l + size r + 1

def height : Tree α → ℕ
  | leaf => 0
  | N l _ r => max (height l) (height r) + 1

def leaves (t : Tree α) := size t + 1

def mset_tree : Tree α → Multiset α
  | leaf => 0
  | N l a r => {a} + (mset_tree l + mset_tree r)

variable {s t l r : Tree α} {x y : α}

/-! ## 22.1  A mergeable priority queue -/

variable [LinearOrder α]

def Below (x : α) (t : Tree α) := ∀ y ∈ mset_tree t, x ≤ y

def heap : Tree α → Prop
  | leaf => True
  | N l a r => Below a l ∧ Below a r ∧ heap l ∧ heap r

def merge : Tree α → Tree α → Tree α
  | leaf, t => t
  | N l a r, leaf => N l a r
  | N l a r, N p b q =>
    if a ≤ b then N (merge (N p b q) r) a l else N (merge (N l a r) q) b p
termination_by s t => size s + size t
decreasing_by all_goals simp only [size]; omega

def empty : Tree α := leaf

def get_min [Inhabited α] : Tree α → α
  | leaf => default
  | N _ a _ => a

def singleton (x : α) : Tree α := N leaf x leaf

def insert (x : α) (t : Tree α) := merge (singleton x) t

def del_min : Tree α → Tree α
  | leaf => leaf
  | N l _ r => merge l r

theorem size_merge (s t : Tree α) : size (merge s t) = size s + size t := by
  induction s, t using merge.induct with
  | case1 | case2 => simp [merge, size]
  | case3 _ _ _ _ _ _ h ih => rw [merge, if_pos h, size, ih, size, size]; omega
  | case4 _ _ _ _ _ _ h ih => rw [merge, if_neg h, size, ih, size, size]; omega

theorem root_below (ht : heap (N l y r)) (hx : x ≤ y) : Below x (N l y r) := by
  intro z hz
  simp only [mset_tree, Multiset.mem_add, Multiset.mem_singleton] at hz
  rcases hz with rfl | hz | hz
  · exact hx
  · exact hx.trans (ht.1 z hz)
  · exact hx.trans (ht.2.1 z hz)

theorem get_min_correct [Inhabited α] (ht : heap t) (hne : t ≠ leaf) :
    IsLeast {y | y ∈ mset_tree t} (get_min t) := by
  cases t with
  | leaf => exact (hne rfl).elim
  | N l a r =>
    refine ⟨?_, fun y hy => root_below ht le_rfl y hy⟩
    simp [get_min, mset_tree]

theorem mset_merge (s t : Tree α) : mset_tree (merge s t) = mset_tree s + mset_tree t := by
  induction s, t using merge.induct with
  | case1 | case2 => simp [merge, mset_tree]
  | case3 _ _ _ _ _ _ h ih =>
    rw [merge, if_pos h, mset_tree, ih]
    simp only [mset_tree]
    ac_rfl
  | case4 _ _ _ _ _ _ h ih =>
    rw [merge, if_neg h, mset_tree, ih]
    simp only [mset_tree]
    ac_rfl

theorem Below.merge_le (hs : Below x s) (ht : Below x t) : Below x (merge s t) := by
  intro y hy
  rw [mset_merge, Multiset.mem_add] at hy
  exact hy.elim (hs y) (ht y)

theorem heap_merge (hs : heap s) (ht : heap t) : heap (merge s t) := by
  induction s, t using merge.induct with
  | case1 => rw [merge]; exact ht
  | case2 => rw [merge]; exact hs
  | case3 _ _ _ _ _ _ h ih =>
    rw [merge, if_pos h]
    exact ⟨(root_below ht h).merge_le hs.2.1, hs.1, ih ht hs.2.2.2, hs.2.2.1⟩
  | case4 _ _ _ _ _ _ h ih =>
    rw [merge, if_neg h]
    exact ⟨(root_below hs (le_of_not_ge h)).merge_le ht.2.1, ht.1, ih hs ht.2.2.2, ht.2.2.1⟩

theorem mset_insert (x : α) (t : Tree α) :
    mset_tree (insert x t) = mset_tree t + {x} := by
  rw [insert, mset_merge, add_comm]
  simp [singleton, mset_tree]

theorem mset_del_min [Inhabited α] (t : Tree α) :
    mset_tree (del_min t) = mset_tree t - {get_min t} := by
  cases t with
  | leaf => simp [del_min, mset_tree]
  | N l a r =>
    rw [del_min, mset_merge, get_min, mset_tree, add_comm ({a} : Multiset α),
        Multiset.add_sub_cancel_right]

theorem heap_insert (x : α) (ht : heap t) : heap (insert x t) :=
  heap_merge (by simp [singleton, heap, Below, mset_tree]) ht

theorem heap_del_min (ht : heap t) : heap (del_min t) := by
  cases t with
  | leaf => trivial
  | N l a r => exact heap_merge ht.2.2.1 ht.2.2.2

/-- Exercise 22.1. Inserting a new minimum makes the entire previous tree
its left child. This works even for ties. -/
theorem insert_le_root (a : α) (h : x ≤ a) (l r : Tree α) :
    insert x (N l a r) = N (N l a r) x leaf := by
  rw [insert, singleton, merge, if_pos h, merge]

def build (xs : List ℕ) := xs.foldl (fun t x => insert x t) leaf

theorem build_descending (k : ℕ) :
    height (build (List.range k).reverse) = k := by
  have aux : ∀ n k : ℕ, ∀ t : Tree ℕ, Below (n + k) t →
      height (((List.range k).reverse.map (fun i => n + i)).foldl
        (fun s a => insert a s) t) = height t + k := by
    intro n k
    induction k with
    | zero => simp
    | succ k ih =>
      intro t ht
      rw [List.range_succ, List.reverse_append, List.map_append, List.foldl_append]
      have he : insert (n + k) t = N t (n + k) leaf := by
        cases t with
        | leaf => rw [insert, singleton, merge]
        | N l a r =>
          apply insert_le_root
          have ha := ht a (by simp [mset_tree])
          omega
      simp only [List.reverse_singleton, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, he]
      have hb : Below (n + k) (N t (n + k) leaf) := by
        intro a ha
        simp only [mset_tree, Multiset.mem_add, Multiset.mem_singleton, Multiset.notMem_zero,
          or_false] at ha
        rcases ha with rfl | ha
        · exact le_rfl
        · exact (Nat.le_succ (n + k)).trans (ht a ha)
      rw [ih _ hb, height, height]
      omega
  simpa [build, height] using aux 0 k leaf (by simp [Below, mset_tree])

/-! ## 22.2  Potential and the two spine counts -/

def rh (l r : Tree α) : ℕ := if size l < size r then 1 else 0

def potential : Tree α → ℕ
  | leaf => 0
  | N l _ r => potential l + potential r + rh l r

def lrh : Tree α → ℕ
  | leaf => 0
  | N l _ r => rh l r + lrh l

def rlh : Tree α → ℕ
  | leaf => 0
  | N l _ r => 1 - rh l r + rlh r

omit [LinearOrder α] in
theorem spine_bounds (t : Tree α) :
    2 ^ lrh t ≤ leaves t ∧ 2 ^ rlh t ≤ leaves t := by
  induction t with
  | leaf => exact ⟨le_rfl, le_rfl⟩
  | N l a r il ir =>
    simp only [leaves, size, lrh, rlh, rh] at *
    split <;> simp only [Nat.sub_self, Nat.sub_zero, zero_add, pow_add, pow_one] <;> omega

omit [LinearOrder α] in
/-- Equation (22.1). -/
theorem spine_logs (t : Tree α) :
    (lrh t : ℝ) ≤ Real.logb 2 (leaves t) ∧ (rlh t : ℝ) ≤ Real.logb 2 (leaves t) := by
  have hp : (0 : ℝ) < leaves t := by unfold leaves; positivity
  rw [Real.le_logb_iff_rpow_le (by norm_num) hp, Real.le_logb_iff_rpow_le (by norm_num) hp,
    Real.rpow_natCast, Real.rpow_natCast]
  exact_mod_cast spine_bounds t

def Tmerge : Tree α → Tree α → ℕ
  | leaf, _ => 1
  | N _ _ _, leaf => 1
  | N l a r, N p b q =>
    (if a ≤ b then Tmerge (N p b q) r else Tmerge (N l a r) q) + 1
termination_by s t => size s + size t
decreasing_by all_goals simp only [size]; omega

def Tinsert (x : α) (t : Tree α) := Tmerge (singleton x) t + 1

def Tdel_min : Tree α → ℕ
  | leaf => 1
  | N l _ r => Tmerge l r + 1

/-- Lemma 22.1. -/
theorem merge_spine (s t : Tree α) :
    (Tmerge s t : ℤ) + potential (merge s t) - potential s - potential t ≤
      (lrh (merge s t) : ℤ) + rlh s + rlh t + 1 := by
  induction s, t using merge.induct with
  | case1 | case2 => rw [Tmerge, merge, potential]; omega
  | case3 l a r p b q h ih =>
    rw [merge, if_pos h, Tmerge, if_pos h]
    simp only [potential, lrh, rlh] at ih ⊢
    have : rh l r ≤ 1 := by unfold rh; split <;> omega
    omega
  | case4 l a r p b q h ih =>
    rw [merge, if_neg h, Tmerge, if_neg h]
    simp only [potential, lrh, rlh] at ih ⊢
    have : rh p q ≤ 1 := by unfold rh; split <;> omega
    omega

theorem merge_amortized (s t : Tree α) :
    (Tmerge s t : ℝ) + potential (merge s t) - potential s - potential t ≤
      3 * Real.logb 2 ((leaves s : ℝ) + leaves t) + 1 := by
  have h : (Tmerge s t : ℝ) + potential (merge s t) - potential s - potential t ≤
      (lrh (merge s t) : ℝ) + rlh s + rlh t + 1 := by exact_mod_cast merge_spine s t
  have mono : ∀ u : Tree α, leaves u ≤ leaves s + leaves t →
      Real.logb 2 (leaves u) ≤ Real.logb 2 ((leaves s : ℝ) + leaves t) := by
    intro u hu
    exact Real.logb_le_logb_of_le (by norm_num) (by unfold leaves; positivity) (by exact_mod_cast hu)
  have m := (spine_logs (merge s t)).1.trans (mono _ (by simp only [leaves, size_merge]; omega))
  have a := (spine_logs s).2.trans (mono _ (by omega))
  have b := (spine_logs t).2.trans (mono _ (by omega))
  linarith

theorem insert_amortized (x : α) (t : Tree α) :
    (Tinsert x t : ℝ) + potential (insert x t) - potential t ≤
      3 * Real.logb 2 ((leaves t : ℝ) + 2) + 2 := by
  have h := merge_amortized (singleton x) t
  have e : (leaves (singleton x) : ℝ) = 2 := by norm_num [singleton, leaves, size]
  rw [e, add_comm (2:ℝ), show potential (singleton x) = 0 by rfl, Nat.cast_zero] at h
  rw [Tinsert, insert, Nat.cast_add, Nat.cast_one]
  linarith

theorem del_min_amortized (t : Tree α) :
    (Tdel_min t : ℝ) + potential (del_min t) - potential t ≤
      3 * Real.logb 2 ((leaves t : ℝ) + 2) + 2 := by
  cases t with
  | leaf =>
    have h := Real.logb_nonneg (b := 2) (by norm_num) (x := (leaves (leaf : Tree α) : ℝ) + 2)
      (by norm_num [leaves, size])
    rw [Tdel_min, del_min, Nat.cast_one]
    linarith
  | N l a r =>
    have e : (leaves (N l a r) : ℝ) = (leaves l : ℝ) + leaves r := by
      exact_mod_cast (show leaves (N l a r) = leaves l + leaves r by simp only [leaves, size]; omega)
    have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (show (0:ℝ) < (leaves l : ℝ) + leaves r by unfold leaves; positivity)
      (show (leaves l : ℝ) + leaves r ≤ (leaves l : ℝ) + leaves r + 2 by linarith)
    rw [Tdel_min, del_min, potential, e]
    push_cast
    linarith [merge_amortized l r, show 0 ≤ (rh l r : ℝ) by positivity]

end FunctionalAlgorithms.SkewHeaps
