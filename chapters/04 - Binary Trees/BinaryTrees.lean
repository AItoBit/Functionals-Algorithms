import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Basic

/-!
# Binary trees

Chapter 4 of *Functional Algorithms, Verified!* (April 4, 2021 draft, pp. 49–59).
External leaves carry no label. Heights count edges down to those leaves.
-/

namespace FunctionalAlgorithms.BinaryTrees

universe u v
variable {α : Type u} {β : Type v}

inductive Tree (α : Type u) where
  | leaf
  | node (l : Tree α) (a : α) (r : Tree α)
  deriving Repr, DecidableEq, Inhabited

open Tree

/-! ## 4.1 Basic functions -/

def set_tree : Tree α → Set α
  | leaf => ∅
  | node l x r => set_tree l ∪ {x} ∪ set_tree r

def map_tree (f : α → β) : Tree α → Tree β
  | leaf => leaf
  | node l x r => node (map_tree f l) (f x) (map_tree f r)

def inorder : Tree α → List α
  | leaf => []
  | node l x r => inorder l ++ x :: inorder r

def preorder : Tree α → List α
  | leaf => []
  | node l x r => x :: (preorder l ++ preorder r)

def postorder : Tree α → List α
  | leaf => []
  | node l x r => postorder l ++ postorder r ++ [x]

def size : Tree α → ℕ
  | leaf => 0
  | node l _ r => size l + size r + 1

def size1 : Tree α → ℕ
  | leaf => 1
  | node l _ r => size1 l + size1 r

def height : Tree α → ℕ
  | leaf => 0
  | node l _ r => max (height l) (height r) + 1

def min_height : Tree α → ℕ
  | leaf => 0
  | node l _ r => min (min_height l) (min_height r) + 1

def subtrees : Tree α → Set (Tree α)
  | leaf => {leaf}
  | node l x r => {node l x r} ∪ subtrees l ∪ subtrees r

def complete : Tree α → Prop
  | leaf => True
  | node l _ r => height l = height r ∧ complete l ∧ complete r

def acomplete (t : Tree α) : Prop := height t - min_height t ≤ 1

theorem mem_inorder {x : α} {t : Tree α} : x ∈ inorder t ↔ x ∈ set_tree t := by
  induction t with
  | leaf => simp [inorder, set_tree]
  | node l a r il ir => simp [inorder, set_tree, il, ir, or_assoc, or_left_comm]

theorem length_inorder (t : Tree α) : (inorder t).length = size t := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => simp [inorder, size, il, ir, Nat.add_assoc]

theorem size1_eq (t : Tree α) : size1 t = size t + 1 := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => rw [size1, size, il, ir]; omega

theorem height_le_size (t : Tree α) : height t ≤ size t := by
  induction t with
  | leaf => exact le_rfl
  | node _ _ _ il ir => rw [height, size]; omega

theorem min_height_le_height (t : Tree α) : min_height t ≤ height t := by
  induction t with
  | leaf => exact le_rfl
  | node _ _ _ il ir => rw [min_height, height]; omega

theorem pow_min_height_le_size1 (t : Tree α) : 2 ^ min_height t ≤ size1 t := by
  induction t with
  | leaf => exact le_rfl
  | node l _ r il ir =>
    rw [size1, min_height, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left _ _)).trans il)
      ((Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right _ _)).trans ir)

theorem size1_le_pow_height (t : Tree α) : size1 t ≤ 2 ^ height t := by
  induction t with
  | leaf => exact le_rfl
  | node l _ r il ir =>
    rw [size1, height, Nat.pow_succ, Nat.mul_two]
    exact Nat.add_le_add
      (il.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (ir.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

theorem mem_subtrees_self (t : Tree α) : t ∈ subtrees t := by
  cases t <;> simp [subtrees]

theorem height_le_of_subtree {s t : Tree α} (h : s ∈ subtrees t) :
    height s ≤ height t := by
  induction t with
  | leaf =>
    simp [subtrees] at h
    rw [h]
  | node l x r il ir =>
    simp only [subtrees, Set.mem_union, Set.mem_singleton_iff] at h
    rcases h with (rfl | hl) | hr
    · exact le_rfl
    · rw [height]; have := il hl; omega
    · rw [height]; have := ir hr; omega

/-- Exercise 4.1. Traverse without concatenating intermediate lists. -/
def inorder2 : Tree α → List α → List α
  | leaf, xs => xs
  | node l a r, xs => inorder2 l (a :: inorder2 r xs)

theorem inorder2_eq (t : Tree α) (xs : List α) : inorder2 t xs = inorder t ++ xs := by
  induction t generalizing xs with
  | leaf => rfl
  | node _ _ _ il ir => simp [inorder2, inorder, il, ir]

/-- Count one step per recursive invocation, including the terminal calls. -/
def Tinorder2 : Tree α → ℕ
  | leaf => 1
  | node l _ r => Tinorder2 l + Tinorder2 r + 1

theorem Tinorder2_eq (t : Tree α) : Tinorder2 t = 2 * size t + 1 := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => rw [Tinorder2, size, il, ir]; omega

/-! ## 4.2 Complete trees -/

/-- Lemma 4.1. All root-to-leaf paths have the same length. -/
theorem complete_iff_heights (t : Tree α) : complete t ↔ min_height t = height t := by
  induction t with
  | leaf => simp [complete, min_height, height]
  | node l _ r il ir =>
    rw [complete, min_height, height, il, ir]
    have := min_height_le_height l
    have := min_height_le_height r
    omega

/-- Lemma 4.2. -/
theorem complete_size1 {t : Tree α} (h : complete t) : size1 t = 2 ^ height t := by
  apply le_antisymm (size1_le_pow_height t)
  rw [← (complete_iff_heights t).mp h]
  exact pow_min_height_le_size1 t

/-- Corollary 4.5. Equality at the upper bound forces equality on both subtrees. -/
theorem complete_iff_size1 (t : Tree α) : complete t ↔ size1 t = 2 ^ height t := by
  refine ⟨complete_size1, ?_⟩
  induction t with
  | leaf => exact fun _ => trivial
  | node l a r il ir =>
    intro h
    rw [size1, height, Nat.pow_succ] at h
    have hl := size1_le_pow_height l
    have hr := size1_le_pow_height r
    have hl' := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left (height l) (height r))
    have hr' := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right (height l) (height r))
    have he : height l = height r := by
      apply le_antisymm <;> apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp <;> omega
    exact ⟨he, il (by omega), ir (by omega)⟩

/-- Lemma 4.3. -/
theorem incomplete_size1_lt {t : Tree α} (h : ¬ complete t) : size1 t < 2 ^ height t :=
  lt_of_le_of_ne (size1_le_pow_height t) (mt (complete_iff_size1 t).mpr h)

/-- The dual equality characterization used in Lemma 4.4. -/
theorem complete_iff_min_size1 (t : Tree α) : complete t ↔ size1 t = 2 ^ min_height t := by
  constructor
  · intro h
    rw [(complete_iff_heights t).mp h]
    exact complete_size1 h
  induction t with
  | leaf => exact fun _ => trivial
  | node l a r il ir =>
    intro h
    rw [size1, min_height, Nat.pow_succ] at h
    have hl := pow_min_height_le_size1 l
    have hr := pow_min_height_le_size1 r
    have hl' := Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_left (min_height l) (min_height r))
    have hr' := Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right (min_height l) (min_height r))
    have he : min_height l = min_height r := by
      apply le_antisymm <;> apply (Nat.pow_le_pow_iff_right Nat.one_lt_two).mp <;> omega
    have cl := il (by omega)
    have cr := ir (by omega)
    rw [(complete_iff_heights l).mp cl, (complete_iff_heights r).mp cr] at he
    exact ⟨he, cl, cr⟩

/-- Lemma 4.4. -/
theorem incomplete_pow_lt_size1 {t : Tree α} (h : ¬ complete t) :
    2 ^ min_height t < size1 t :=
  lt_of_le_of_ne (pow_min_height_le_size1 t) (Ne.symm (mt (complete_iff_min_size1 t).mpr h))

/-! ### Exercise 4.2

Cache the winner's height and whether it covers the entire subtree. Every input
node is visited once. No tree equality test or separate height traversal is needed.
-/

structure Scan (α : Type u) where
  best : Tree α
  depth : ℕ
  whole : Bool

def scan : Tree α → Scan α
  | leaf => ⟨leaf, 0, true⟩
  | node l x r =>
    let p := scan l
    let q := scan r
    if p.whole = true ∧ q.whole = true ∧ p.depth = q.depth then
      ⟨node l x r, p.depth + 1, true⟩
    else if q.depth ≤ p.depth then ⟨p.best, p.depth, false⟩
    else ⟨q.best, q.depth, false⟩

def mcs (t : Tree α) : Tree α := (scan t).best

structure ScanSpec (t : Tree α) (s : Scan α) : Prop where
  subtree : s.best ∈ subtrees t
  full : complete s.best
  depth : s.depth = height s.best
  covers : s.whole = true ↔ complete t
  exactHeight : complete t → s.depth = height t
  maximal : ∀ u ∈ subtrees t, complete u → height u ≤ s.depth

theorem scan_spec (t : Tree α) : ScanSpec t (scan t) := by
  induction t with
  | leaf =>
    rw [scan]
    exact ⟨mem_subtrees_self _, trivial, rfl, by simp [complete], fun _ => rfl,
      fun _ hu _ => height_le_of_subtree hu⟩
  | node l x r il ir =>
    have criterion : ((scan l).whole = true ∧ (scan r).whole = true ∧
        (scan l).depth = (scan r).depth) ↔ complete (node l x r) := by
      rw [il.covers, ir.covers, complete]
      constructor
      · rintro ⟨cl, cr, h⟩
        rw [il.exactHeight cl, ir.exactHeight cr] at h
        exact ⟨h, cl, cr⟩
      · rintro ⟨h, cl, cr⟩
        exact ⟨cl, cr, by rw [il.exactHeight cl, ir.exactHeight cr, h]⟩
    rw [scan]
    by_cases htest : (scan l).whole = true ∧ (scan r).whole = true ∧
        (scan l).depth = (scan r).depth
    · have c := criterion.mp htest
      rw [if_pos htest]
      have h : (scan l).depth + 1 = height (node l x r) := by
        rw [height, il.exactHeight c.2.1, c.1, max_self]
      exact ⟨mem_subtrees_self _, c, h, iff_of_true rfl c, fun _ => h,
        fun _ hu _ => (height_le_of_subtree hu).trans h.ge⟩
    · have c := mt criterion.mpr htest
      rw [if_neg htest]
      have upper : ∀ u ∈ subtrees (node l x r), complete u →
          height u ≤ max (scan l).depth (scan r).depth := by
        intro u hu cu
        simp only [subtrees, Set.mem_union, Set.mem_singleton_iff] at hu
        rcases hu with (rfl | hl) | hr
        · exact (c cu).elim
        · exact (il.maximal _ hl cu).trans (le_max_left _ _)
        · exact (ir.maximal _ hr cu).trans (le_max_right _ _)
      by_cases h : (scan r).depth ≤ (scan l).depth
      · rw [if_pos h]
        rw [max_eq_left h] at upper
        refine ⟨?_, il.full, il.depth, by simp [c], fun h' => (c h').elim, upper⟩
        exact Or.inl (Or.inr il.subtree)
      · rw [if_neg h]
        rw [max_eq_right (le_of_not_ge h)] at upper
        refine ⟨?_, ir.full, ir.depth, by simp [c], fun h' => (c h').elim, upper⟩
        exact Or.inr ir.subtree

theorem mcs_subtree (t : Tree α) : mcs t ∈ subtrees t := (scan_spec t).subtree

theorem mcs_complete (t : Tree α) : complete (mcs t) := (scan_spec t).full

theorem mcs_maximal {u t : Tree α} (hu : u ∈ subtrees t) (cu : complete u) :
    height u ≤ height (mcs t) :=
  ((scan_spec t).maximal _ hu cu).trans (scan_spec t).depth.le

/-! ## 4.3 Almost complete trees -/

/-- Lemma 4.7. -/
theorem acomplete_height {t : Tree α} (h : acomplete t) :
    height t = Nat.clog 2 (size1 t) := by
  by_cases c : complete t
  · rw [complete_size1 c, Nat.clog_pow _ _ Nat.one_lt_two]
  apply le_antisymm
  · have := (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (incomplete_pow_lt_size1 c)
    unfold acomplete at h
    omega
  · exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (size1_le_pow_height t)

/-- Lemma 4.6. An almost complete tree minimizes height at fixed size.
The two trees need not even have the same label type. -/
theorem acomplete_minimal {s : Tree α} {t : Tree β} (hs : acomplete s)
    (h : size s ≤ size t) : height s ≤ height t := by
  rw [acomplete_height hs, Nat.clog_le_iff_le_pow Nat.one_lt_two]
  refine le_trans ?_ (size1_le_pow_height t)
  simpa only [size1_eq, Nat.add_le_add_iff_right] using h

/-- Lemma 4.8. -/
theorem acomplete_min_height {t : Tree α} (h : acomplete t) :
    min_height t = Nat.log 2 (size1 t) := by
  by_cases c : complete t
  · rw [complete_size1 c, Nat.log_pow Nat.one_lt_two, (complete_iff_heights t).mp c]
  apply le_antisymm
  · exact Nat.le_log_of_pow_le Nat.one_lt_two (pow_min_height_le_size1 t)
  · have hpos : size1 t ≠ 0 := by simp [size1_eq]
    have := Nat.log_lt_of_lt_pow hpos (incomplete_size1_lt c)
    unfold acomplete at h
    omega

/-- Exercise 4.3. If one side is shorter, it must be complete. -/
theorem acomplete_node_iff (l r : Tree α) (x : α) :
    acomplete (node l x r) ↔
      acomplete l ∧ acomplete r ∧
      height l ≤ height r + 1 ∧ height r ≤ height l + 1 ∧
      (height l < height r → complete l) ∧ (height r < height l → complete r) := by
  have := min_height_le_height l
  have := min_height_le_height r
  simp only [acomplete, height, min_height, complete_iff_heights]
  omega

/-! ### 4.3.1 Balancing by consuming a prefix

The second component is the unconsumed suffix. A short list is handled by
returning the tree built so far when the requested root is missing.
This makes the function total without requiring a default element of α.
-/

def bal (n : ℕ) (xs : List α) : Tree α × List α :=
  if n = 0 then (leaf, xs) else
    let m := n / 2
    let p := bal m xs
    match p.2 with
    | [] => (p.1, [])
    | x :: ys =>
      let q := bal (n - 1 - m) ys
      (node p.1 x q.1, q.2)
termination_by n
decreasing_by all_goals omega

def bal_list (n : ℕ) (xs : List α) : Tree α := (bal n xs).1

def balance_list (xs : List α) : Tree α := bal_list xs.length xs

def bal_tree (n : ℕ) (t : Tree α) : Tree α := bal_list n (inorder t)

def balance_tree (t : Tree α) : Tree α := bal_tree (size t) t

/-- All four facts are proved together to retain the suffix-length invariant. -/
theorem bal_spec (n : ℕ) (xs : List α) (h : n ≤ xs.length) :
    xs = inorder (bal n xs).1 ++ (bal n xs).2 ∧ size (bal n xs).1 = n ∧
    height (bal n xs).1 = Nat.clog 2 (n + 1) ∧
    min_height (bal n xs).1 = Nat.log 2 (n + 1) := by
  induction n using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      rw [bal]
      simp [inorder, size, height, min_height]
    let m := n / 2
    let k := n - 1 - m
    have hm : m < n := by unfold m; omega
    have hk : k < n := by unfold k; omega
    have hl := ih m hm xs (by omega)
    obtain ⟨l, ys, hp⟩ : ∃ l ys, bal m xs = (l, ys) := ⟨(bal m xs).1, (bal m xs).2, rfl⟩
    rw [hp] at hl
    obtain ⟨hxs, sl, ul, dl⟩ := hl
    dsimp only at hxs sl ul dl
    have hlen := congrArg List.length hxs
    rw [List.length_append, length_inorder, sl] at hlen
    cases ys with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons x ys =>
      rw [List.length_cons] at hlen
      have hy : k ≤ ys.length := by unfold k; omega
      obtain ⟨hys, sr, ur, dr⟩ := ih k hk ys hy
      rw [bal, if_neg hn]
      unfold m at hp
      simp only [hp, inorder, size, height, min_height]
      change (xs = (inorder l ++ x :: inorder (bal k ys).1) ++ (bal k ys).2) ∧
        size l + size (bal k ys).1 + 1 = n ∧
        max (height l) (height (bal k ys).1) + 1 = Nat.clog 2 (n+1) ∧
        min (min_height l) (min_height (bal k ys).1) + 1 = Nat.log 2 (n+1)
      have hkm : k + 1 ≤ m + 1 := by unfold k m; omega
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.append_assoc, List.cons_append, ← hys, ← hxs]
      · rw [sl, sr]; unfold k; omega
      · rw [ul, ur, max_eq_left (Nat.clog_mono_right 2 hkm),
          Nat.clog_of_two_le Nat.one_lt_two (show 2 ≤ n + 1 by omega)]
        rw [show (n + 1 + 2 - 1) / 2 = m + 1 by unfold m; omega]
      · rw [dl, dr, min_eq_right (Nat.log_mono_right hkm),
          Nat.log_of_one_lt_of_le Nat.one_lt_two (show 2 ≤ n + 1 by omega)]
        rw [show (n + 1) / 2 = k + 1 by unfold k m; omega]

/-- Lemma 4.9. -/
theorem bal_correct {n : ℕ} {xs zs : List α} {t : Tree α}
    (hn : n ≤ xs.length) (h : bal n xs = (t, zs)) :
    xs = inorder t ++ zs ∧ size t = n := by
  have p := bal_spec n xs hn
  rw [h] at p
  exact ⟨p.1, p.2.1⟩

theorem bal_list_inorder {n : ℕ} {xs : List α} (h : n ≤ xs.length) :
    inorder (bal_list n xs) = xs.take n := by
  have p := bal_spec n xs h
  exact ((congrArg (List.take n) p.1).trans
    (List.take_left' ((length_inorder _).trans p.2.1))).symm

theorem bal_suffix {n : ℕ} {xs : List α} (h : n ≤ xs.length) :
    (bal n xs).2 = xs.drop n := by
  have p := bal_spec n xs h
  exact ((congrArg (List.drop n) p.1).trans
    (List.drop_left' ((length_inorder _).trans p.2.1))).symm

theorem balance_list_inorder (xs : List α) : inorder (balance_list xs) = xs := by
  rw [balance_list, bal_list_inorder le_rfl, List.take_length]

theorem bal_tree_inorder {n : ℕ} {t : Tree α} (h : n ≤ size t) :
    inorder (bal_tree n t) = (inorder t).take n :=
  bal_list_inorder (by rwa [length_inorder])

theorem balance_tree_inorder (t : Tree α) : inorder (balance_tree t) = inorder t := by
  rw [balance_tree, bal_tree_inorder le_rfl, ← length_inorder, List.take_length]

/-- Lemma 4.10. -/
theorem bal_height {n : ℕ} {xs zs : List α} {t : Tree α}
    (hn : n ≤ xs.length) (h : bal n xs = (t, zs)) :
    height t = Nat.clog 2 (n + 1) := by
  have p := bal_spec n xs hn
  rw [h] at p
  exact p.2.2.1

/-- Lemma 4.11. -/
theorem bal_min_height {n : ℕ} {xs zs : List α} {t : Tree α}
    (hn : n ≤ xs.length) (h : bal n xs = (t, zs)) :
    min_height t = Nat.log 2 (n + 1) := by
  have p := bal_spec n xs hn
  rw [h] at p
  exact p.2.2.2

/-- Corollary 4.12. -/
theorem bal_acomplete {n : ℕ} {xs zs : List α} {t : Tree α}
    (hn : n ≤ xs.length) (h : bal n xs = (t, zs)) : acomplete t := by
  rw [acomplete, bal_height hn h, bal_min_height hn h]
  have hc := (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
    (Nat.lt_pow_succ_log_self Nat.one_lt_two (n+1)).le
  omega

theorem bal_list_acomplete {n : ℕ} {xs : List α} (hn : n ≤ xs.length) :
    acomplete (bal_list n xs) := bal_acomplete (zs := (bal n xs).2) hn rfl

theorem balance_list_acomplete (xs : List α) : acomplete (balance_list xs) :=
  bal_list_acomplete le_rfl

theorem bal_tree_acomplete {n : ℕ} {t : Tree α} (hn : n ≤ size t) :
    acomplete (bal_tree n t) := bal_list_acomplete (by rwa [length_inorder])

theorem balance_tree_acomplete (t : Tree α) : acomplete (balance_tree t) :=
  bal_tree_acomplete le_rfl

/-- Exercise 4.4. Canonical call count when the prefix to consume exists.
Each nonterminal invocation splits the numerical budget, not the list. -/
def Tbal (n : ℕ) : ℕ :=
  if n = 0 then 1 else Tbal (n / 2) + Tbal (n - 1 - n / 2) + 1
termination_by n
decreasing_by all_goals omega

theorem Tbal_eq (n : ℕ) : Tbal n = 2 * n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Tbal]
    split
    · omega
    · rw [ih (n / 2) (by omega), ih (n - 1 - n / 2) (by omega)]
      omega

/-! ## 4.4 Augmented trees -/

def aug_inorder : Tree (α × β) → List α
  | leaf => []
  | node l p r => aug_inorder l ++ p.1 :: aug_inorder r

def aug_set_tree (t : Tree (α × β)) : Set α := set_tree (map_tree Prod.fst t)

theorem aug_inorder_eq_map (t : Tree (α × β)) :
    aug_inorder t = (inorder t).map Prod.fst := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => simp [aug_inorder, inorder, il, ir]

theorem aug_inorder_eq_inorder (t : Tree (α × β)) :
    aug_inorder t = inorder (map_tree Prod.fst t) := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => simp [aug_inorder, inorder, map_tree, il, ir]

theorem map_tree_size (f : α → β) (t : Tree α) : size (map_tree f t) = size t := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => simp [map_tree, size, il, ir]

theorem map_tree_height (f : α → β) (t : Tree α) : height (map_tree f t) = height t := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => simp [map_tree, height, il, ir]

/-! ### 4.4.1 General cache invariant and smart constructor -/

section Cache

variable (zero : β) (f : β → α → β → β)

def F : Tree (α × β) → β
  | leaf => zero
  | node l p r => f (F l) p.1 (F r)

def b_val : Tree (α × β) → β
  | leaf => zero
  | node _ p _ => p.2

def node_f (l : Tree (α × β)) (a : α) (r : Tree (α × β)) : Tree (α × β) :=
  node l (a, f (b_val zero l) a (b_val zero r)) r

def invar_f : Tree (α × β) → Prop
  | leaf => True
  | node l p r =>
    p.2 = f (b_val zero l) p.1 (b_val zero r) ∧ invar_f l ∧ invar_f r

theorem invar_node_f {l r : Tree (α × β)} (a : α)
    (hl : invar_f zero f l) (hr : invar_f zero f r) :
    invar_f zero f (node_f zero f l a r) := ⟨rfl, hl, hr⟩

theorem b_val_eq_F {t : Tree (α × β)} (h : invar_f zero f t) : b_val zero t = F zero f t := by
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    rw [b_val, F, h.1, il h.2.1, ir h.2.2]

end Cache

def sizeStep (l : ℕ) (_ : α) (r : ℕ) : ℕ := l + r + 1

def sz : Tree (α × ℕ) → ℕ := b_val 0

def node_sz : Tree (α × ℕ) → α → Tree (α × ℕ) → Tree (α × ℕ) := node_f 0 sizeStep

def invar_sz : Tree (α × ℕ) → Prop := invar_f 0 sizeStep

theorem invar_node_sz {l r : Tree (α × ℕ)} (a : α) (hl : invar_sz l) (hr : invar_sz r) :
    invar_sz (node_sz l a r) := invar_node_f 0 sizeStep a hl hr

theorem sz_correct {t : Tree (α × ℕ)} (h : invar_sz t) : sz t = size t := by
  refine (b_val_eq_F 0 sizeStep h).trans ?_
  clear h
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => rw [F, size, il, ir]; rfl

/-! ### Exercise 4.5. Store completeness together with height. -/

instance (t : Tree α) : Decidable (complete t) :=
  decidable_of_iff (min_height t = height t) (complete_iff_heights t).symm

abbrev CHTree (α : Type u) := Tree (α × (Bool × ℕ))

def chStep (l : Bool × ℕ) (_ : α) (r : Bool × ℕ) : Bool × ℕ :=
  (decide (l.2 = r.2) && l.1 && r.1, max l.2 r.2 + 1)

def ch : CHTree α → Bool × ℕ := b_val (true, 0)

def node_ch : CHTree α → α → CHTree α → CHTree α := node_f (true, 0) chStep

def invar_ch : CHTree α → Prop := invar_f (true, 0) chStep

theorem invar_node_ch {l r : CHTree α} (a : α) (hl : invar_ch l) (hr : invar_ch r) :
    invar_ch (node_ch l a r) := invar_node_f (true, 0) chStep a hl hr

theorem ch_correct {t : CHTree α} (h : invar_ch t) :
    ch t = (decide (complete t), height t) := by
  refine (b_val_eq_F (true, 0) chStep h).trans ?_
  clear h
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    rw [F, il, ir, height]
    apply Prod.ext
    · apply Bool.eq_iff_iff.mpr
      simp only [chStep, Bool.and_eq_true, decide_eq_true_eq, complete, and_assoc]
    · rfl

/-! ### Exercise 4.6. A maximum cache with no sentinel key. -/

section Maximum
variable [LinearOrder α]

abbrev MaxTree (α : Type u) := Tree (α × Option α)

def mxStep (l : Option α) (a : α) (r : Option α) : Option α :=
  some (max (l.getD a) (max a (r.getD a)))

def mx : MaxTree α → Option α := b_val none

def node_mx : MaxTree α → α → MaxTree α → MaxTree α := node_f none mxStep

def invar_mx : MaxTree α → Prop := invar_f none mxStep

theorem invar_node_mx {l r : MaxTree α} (a : α) (hl : invar_mx l) (hr : invar_mx r) :
    invar_mx (node_mx l a r) := invar_node_f none mxStep a hl hr

theorem mxStep_le (l r : Option α) (a b : α) :
    (mxStep l a r).getD b ≤ b ↔ (l.getD b ≤ b ∧ a ≤ b) ∧ r.getD b ≤ b := by
  cases l <;> cases r <;> simp [mxStep]
  tauto

theorem mx_fold_le (t : MaxTree α) (b : α) :
    (F none mxStep t).getD b ≤ b ↔ ∀ a ∈ aug_set_tree t, a ≤ b := by
  induction t with
  | leaf => simp [F, aug_set_tree, map_tree, set_tree]
  | node l p r il ir =>
    rw [F, mxStep_le, il, ir]
    simp only [aug_set_tree, map_tree, set_tree, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨hl, ha⟩, hr⟩ a ((h | h) | h)
      · exact hl a h
      · exact h.symm ▸ ha
      · exact hr a h
    · intro h
      exact ⟨⟨fun a h' => h a (.inl (.inl h')), h p.1 (.inl (.inr rfl))⟩,
        fun a h' => h a (.inr h')⟩

/-- A finite representation of the set of labels. -/
def labels (t : MaxTree α) : Finset α := (aug_inorder t).toFinset

theorem mem_labels {t : MaxTree α} {x : α} : x ∈ labels t ↔ x ∈ aug_set_tree t := by
  rw [labels, List.mem_toFinset, aug_inorder_eq_inorder, mem_inorder, aug_set_tree]

theorem labels_nonempty {t : MaxTree α} (h : t ≠ leaf) : (labels t).Nonempty := by
  cases t with
  | leaf => contradiction
  | node l p r => exact ⟨p.1, mem_labels.mpr (.inl (.inr rfl))⟩

theorem mx_correct {t : MaxTree α} (h : invar_mx t) :
    mx t = if ht : t = leaf then none else some ((labels t).max' (labels_nonempty ht)) := by
  refine (b_val_eq_F none mxStep h).trans ?_
  split
  · next ht => rw [ht, F]
  · next ht =>
    have hn := labels_nonempty ht
    obtain ⟨a, ha⟩ : ∃ a, F none mxStep t = some a := by
      cases t with
      | leaf => contradiction
      | node l p r => exact ⟨_, rfl⟩
    rw [ha]
    apply congrArg some
    apply le_antisymm
    · have hmax := (mx_fold_le t ((labels t).max' hn)).mpr
        (fun x hx => Finset.le_max' _ x (mem_labels.mpr hx))
      rw [ha] at hmax
      exact hmax
    · have hbound := (mx_fold_le t a).mp (by rw [ha]; exact le_rfl)
      exact Finset.max'_le _ hn a (fun x hx => hbound x (mem_labels.mp hx))

end Maximum

end FunctionalAlgorithms.BinaryTrees
