import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Functional Algorithms, Verified! — Chapter 15, Leftist Heaps

April 4, 2021 draft, pp. 169–172 and Appendix B.4. The key and cached
minimum height occupy separate fields of the augmented node. The
specification uses multisets of keys, so equal priorities remain distinct
occurrences even when the cached heights agree.
-/

namespace FunctionalAlgorithms.LeftistHeaps

variable {α : Type*}

inductive LHeap (α : Type*) where
  | leaf
  | N (left : LHeap α) (key : α) (rank : ℕ) (right : LHeap α)
  deriving Repr

open LHeap

def mht : LHeap α → ℕ
  | leaf => 0
  | N _ _ n _ => n

def mh : LHeap α → ℕ
  | leaf => 0
  | N l _ _ r => min (mh l) (mh r) + 1

def leaves : LHeap α → ℕ
  | leaf => 1
  | N l _ _ r => leaves l + leaves r

def mset_tree : LHeap α → Multiset α
  | leaf => 0
  | N l a _ r => {a} + (mset_tree l + mset_tree r)

def ltree : LHeap α → Prop
  | leaf => True
  | N l _ n r => mh r ≤ mh l ∧ n = mh r + 1 ∧ ltree l ∧ ltree r

variable {s t l r : LHeap α} {x y : α}

theorem leaves_pos (t : LHeap α) : 0 < leaves t := by
  induction t <;> simp only [leaves] <;> omega

theorem pow_mh_le (t : LHeap α) : 2 ^ mh t ≤ leaves t := by
  induction t with
  | leaf => exact le_rfl
  | N l a n r il ir =>
    have hl := (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left (mh l) (mh r))).trans il
    have hr := (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right (mh l) (mh r))).trans ir
    rw [mh, leaves, pow_succ]
    omega

theorem mht_eq (ht : ltree t) : mht t = mh t := by
  cases t with
  | leaf => rfl
  | N l a n r => rw [mht, mh, min_eq_right ht.1, ht.2.1]

def node (l : LHeap α) (a : α) (r : LHeap α) : LHeap α :=
  if mht r ≤ mht l then N l a (mht r + 1) r else N r a (mht l + 1) l

theorem ltree_node (a : α) (hl : ltree l) (hr : ltree r) : ltree (node l a r) := by
  rw [node, mht_eq hl, mht_eq hr]
  split
  · next h => exact ⟨h, rfl, hl, hr⟩
  · next h => exact ⟨le_of_not_ge h, rfl, hr, hl⟩

theorem mset_node (l : LHeap α) (a : α) (r : LHeap α) :
    mset_tree (node l a r) = {a} + (mset_tree l + mset_tree r) := by
  unfold node
  split <;> rw [mset_tree]
  rw [add_comm (mset_tree r)]

variable [LinearOrder α]

def Below (x : α) (t : LHeap α) := ∀ y ∈ mset_tree t, x ≤ y

def heap : LHeap α → Prop
  | leaf => True
  | N l a _ r => Below a l ∧ Below a r ∧ heap l ∧ heap r

def invar (t : LHeap α) := heap t ∧ ltree t

def merge : LHeap α → LHeap α → LHeap α
  | leaf, t => t
  | N l a n r, leaf => N l a n r
  | N l a n r, N p b k q =>
    if a ≤ b then node l a (merge r (N p b k q)) else node p b (merge (N l a n r) q)
termination_by s t => leaves s + leaves t
decreasing_by
  · exact Nat.add_lt_add_right (Nat.lt_add_of_pos_left (leaves_pos _)) _
  · exact Nat.add_lt_add_left (Nat.lt_add_of_pos_left (leaves_pos _)) _

def empty : LHeap α := leaf

/-- The nonempty precondition is enforced in the minimum theorem. -/
def get_min [Inhabited α] : LHeap α → α
  | leaf => default
  | N _ a _ _ => a

def singleton (x : α) : LHeap α := N leaf x 1 leaf

def insert (x : α) (t : LHeap α) := merge (singleton x) t

def del_min : LHeap α → LHeap α
  | leaf => leaf
  | N l _ _ r => merge l r

/-! ## 15.2  Functional correctness -/

theorem root_below {n : ℕ} (ht : heap (N l y n r)) (hx : x ≤ y) :
    Below x (N l y n r) := by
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
  | N l a n r =>
    refine ⟨?_, fun y hy => root_below ht le_rfl y hy⟩
    simp [get_min, mset_tree]

theorem mset_merge (s t : LHeap α) :
    mset_tree (merge s t) = mset_tree s + mset_tree t := by
  induction s, t using merge.induct with
  | case1 | case2 => simp [merge, mset_tree]
  | case3 _ _ _ _ _ _ _ _ h ih =>
    rw [merge, if_pos h, mset_node, ih, mset_tree]
    simp only [mset_tree, add_assoc]
  | case4 _ _ _ _ _ _ _ _ h ih =>
    rw [merge, if_neg h, mset_node, ih]
    simp only [mset_tree]
    ac_rfl

theorem ltree_merge (hs : ltree s) (ht : ltree t) : ltree (merge s t) := by
  induction s, t using merge.induct with
  | case1 => rw [merge]; exact ht
  | case2 => rw [merge]; exact hs
  | case3 _ _ _ _ _ _ _ _ h ih =>
    rw [merge, if_pos h]
    exact ltree_node _ hs.2.2.1 (ih hs.2.2.2 ht)
  | case4 _ _ _ _ _ _ _ _ h ih =>
    rw [merge, if_neg h]
    exact ltree_node _ ht.2.2.1 (ih hs ht.2.2.2)

theorem Below.merge_le (hs : Below x s) (ht : Below x t) : Below x (merge s t) := by
  intro y hy
  rw [mset_merge, Multiset.mem_add] at hy
  exact hy.elim (hs y) (ht y)

theorem heap_node (hl : heap l) (hr : heap r) (xl : Below x l) (xr : Below x r) :
    heap (node l x r) := by
  unfold node
  split
  · exact ⟨xl, xr, hl, hr⟩
  · exact ⟨xr, xl, hr, hl⟩

theorem heap_merge (hs : heap s) (ht : heap t) : heap (merge s t) := by
  induction s, t using merge.induct with
  | case1 => rw [merge]; exact ht
  | case2 => rw [merge]; exact hs
  | case3 _ _ _ _ _ _ _ _ h ih =>
    rw [merge, if_pos h]
    exact heap_node hs.2.2.1 (ih hs.2.2.2 ht) hs.1 (hs.2.1.merge_le (root_below ht h))
  | case4 _ _ _ _ _ _ _ _ h ih =>
    rw [merge, if_neg h]
    exact heap_node ht.2.2.1 (ih hs ht.2.2.2) ht.1
      ((root_below hs (le_of_not_ge h)).merge_le ht.2.1)

theorem mset_insert (x : α) (t : LHeap α) :
    mset_tree (insert x t) = mset_tree t + {x} := by
  rw [insert, mset_merge, add_comm]
  simp [singleton, mset_tree]

theorem mset_del_min [Inhabited α] (t : LHeap α) :
    mset_tree (del_min t) = mset_tree t - {get_min t} := by
  cases t with
  | leaf => simp [del_min, mset_tree]
  | N l a n r =>
    rw [del_min, mset_merge, get_min, mset_tree, add_comm ({a} : Multiset α),
        Multiset.add_sub_cancel_right]

theorem heap_insert (x : α) (ht : heap t) : heap (insert x t) :=
  heap_merge (by simp [singleton, heap, Below, mset_tree]) ht

theorem ltree_insert (x : α) (ht : ltree t) : ltree (insert x t) :=
  ltree_merge (by simp [singleton, ltree, mh]) ht

theorem heap_del_min (ht : heap t) : heap (del_min t) := by
  cases t with
  | leaf => trivial
  | N l a n r => exact heap_merge ht.2.2.1 ht.2.2.2

theorem ltree_del_min (ht : ltree t) : ltree (del_min t) := by
  cases t with
  | leaf => trivial
  | N l a n r => exact ltree_merge ht.2.2.1 ht.2.2.2

/-! ## 15.3  Canonical costs from Appendix B.4 -/

def Tmerge : LHeap α → LHeap α → ℕ
  | leaf, _ => 1
  | N _ _ _ _, leaf => 1
  | N l a n r, N p b k q =>
    (if a ≤ b then Tmerge r (N p b k q) else Tmerge (N l a n r) q) + 1
termination_by s t => leaves s + leaves t
decreasing_by
  · exact Nat.add_lt_add_right (Nat.lt_add_of_pos_left (leaves_pos _)) _
  · exact Nat.add_lt_add_left (Nat.lt_add_of_pos_left (leaves_pos _)) _

def Tinsert (x : α) (t : LHeap α) := Tmerge (singleton x) t + 1

def Tdel_min : LHeap α → ℕ
  | leaf => 1
  | N l _ _ r => Tmerge l r + 1

theorem Tmerge_mh (hs : ltree s) (ht : ltree t) : Tmerge s t ≤ mh s + mh t + 1 := by
  induction s, t using merge.induct with
  | case1 | case2 => simp [Tmerge, mh]
  | case3 _ _ _ _ _ _ _ _ h ih =>
    specialize ih hs.2.2.2 ht
    rw [Tmerge, if_pos h, mh, min_eq_right hs.1]
    omega
  | case4 _ _ _ _ _ _ _ _ h ih =>
    specialize ih hs ht.2.2.2
    rw [Tmerge, if_neg h, mh, mh, min_eq_right ht.1]
    rw [mh] at ih
    omega

omit [LinearOrder α] in
theorem mh_log (t : LHeap α) : (mh t : ℝ) ≤ Real.logb 2 (leaves t) := by
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast leaves_pos t),
    Real.rpow_natCast]
  exact_mod_cast pow_mh_le t

/-- Equation (15.1). -/
theorem Tmerge_bound (hs : ltree s) (ht : ltree t) :
    (Tmerge s t : ℝ) ≤ Real.logb 2 (leaves s) + Real.logb 2 (leaves t) + 1 := by
  have h : (Tmerge s t : ℝ) ≤ (mh s : ℝ) + mh t + 1 := by exact_mod_cast Tmerge_mh hs ht
  linarith [mh_log s, mh_log t]

theorem Tinsert_bound (x : α) (ht : ltree t) :
    (Tinsert x t : ℝ) ≤ Real.logb 2 (leaves t) + 3 := by
  have hi := Tmerge_mh (show ltree (singleton x) by simp [singleton, ltree, mh]) ht
  have he : Tinsert x t ≤ mh t + 3 := by
    change Tmerge (singleton x) t ≤ 1 + mh t + 1 at hi
    unfold Tinsert
    omega
  have : (Tinsert x t : ℝ) ≤ (mh t : ℝ) + 3 := by exact_mod_cast he
  linarith [mh_log t]

theorem lg_product_lt {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Real.logb 2 u + Real.logb 2 v + 1 < 2 * Real.logb 2 (u + v) := by
  have h := Real.logb_lt_logb (b := 2) (by norm_num) (show 0 < u * v * 2 by positivity)
    (show u * v * 2 < (u + v)^2 by nlinarith [sq_pos_of_pos hu, sq_nonneg v])
  have h2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [Real.logb_mul (by positivity) (by norm_num), Real.logb_mul hu.ne' hv.ne', h2, Real.logb_pow] at h
  norm_num at h
  exact h

theorem Tdel_min_bound (ht : ltree t) :
    (Tdel_min t : ℝ) ≤ 2 * Real.logb 2 (leaves t) + 1 := by
  cases t with
  | leaf => simp [Tdel_min, leaves]
  | N l a n r =>
    have hl : (0 : ℝ) < leaves l := by exact_mod_cast leaves_pos l
    have hr : (0 : ℝ) < leaves r := by exact_mod_cast leaves_pos r
    rw [Tdel_min, leaves, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    linarith [Tmerge_bound ht.2.2.1 ht.2.2.2, lg_product_lt hl hr]

end FunctionalAlgorithms.LeftistHeaps
