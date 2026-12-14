import BinaryTrees
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# AVL trees

Chapter 9 of *Functional Algorithms, Verified!* (April 4, 2021 draft, pp. 101–112).
The algorithms on trees with cached heights are parameterized by the allowed
height gap, so the proofs also handle the generalization from Exercise 9.4.
-/

namespace FunctionalAlgorithms.AVL
open FunctionalAlgorithms.BinaryTrees
open FunctionalAlgorithms.BinaryTrees.Tree (leaf)

universe u v
variable {α : Type u} {β : Type v}

abbrev TreeHT (α : Type u) := BinaryTrees.Tree (α × ℕ)

def ht : TreeHT α → ℕ
  | leaf => 0
  | .node _ p _ => p.2

def node (l : TreeHT α) (a : α) (r : TreeHT α) : TreeHT α :=
  .node l (a, max (ht l) (ht r) + 1) r

/-- Two natural inequalities express the bound on the absolute integer difference. -/
def valid (m : ℕ) : TreeHT α → Prop
  | leaf => True
  | .node l p r => height l ≤ height r + m ∧ height r ≤ height l + m ∧
    p.2 = max (height l) (height r) + 1 ∧ valid m l ∧ valid m r

abbrev avl (t : TreeHT α) : Prop := valid 1 t

variable {m : ℕ}

theorem ht_correct {t : TreeHT α} (h : valid m t) : ht t = height t := by
  cases t with
  | leaf => rfl
  | node _ _ _ => exact h.2.2.1

theorem node_valid {l r : TreeHT α} (a : α) (hl : valid m l) (hr : valid m r)
    (dl : height l ≤ height r + m) (dr : height r ≤ height l + m) :
    valid m (node l a r) := by
  exact ⟨dl, dr, by simp only [ht_correct hl, ht_correct hr], hl, hr⟩

theorem node_height (l r : TreeHT α) (a : α) :
    height (node l a r) = max (height l) (height r) + 1 := rfl

/-! ## 9.1 Logarithmic height -/

/-- Lemma 9.1. -/
theorem fib_le_size1 {t : TreeHT α} (h : avl t) : Nat.fib (height t + 2) ≤ size1 t := by
  induction t with
  | leaf => exact le_rfl
  | node l p r il ir =>
    obtain ⟨dl, dr, _, hl, hr⟩ := h
    specialize il hl
    specialize ir hr
    rw [height, size1, Nat.fib_add_two]
    rcases le_total (height l) (height r) with h | h
    · rw [max_eq_right h]
      exact Nat.add_le_add ((Nat.fib_mono (by omega : height r + 1 ≤ height l + 2)).trans il) ir
    · rw [max_eq_left h, Nat.add_comm (size1 l)]
      exact Nat.add_le_add ((Nat.fib_mono (by omega : height l + 1 ≤ height r + 2)).trans ir) il

noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_bounds : 1 < phi ∧ phi ≤ 2 := by
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hn := Real.sqrt_nonneg 5
  unfold phi
  constructor <;> nlinarith

theorem phi_sq : phi ^ 2 = phi + 1 := by
  unfold phi
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Lemma 9.2. -/
theorem phi_pow_le_fib (n : ℕ) : phi ^ n ≤ (Nat.fib (n + 2) : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [pow_one, show Nat.fib (1 + 2) = 2 by decide]
    simpa using phi_bounds.2
  | more n h₀ h₁ =>
    rw [Nat.fib_add_two (n := n + 2), Nat.cast_add, pow_add, phi_sq, mul_add, mul_one,
      ← pow_succ, add_comm]
    exact add_le_add h₀ h₁

/-- Corollary 9.3 with the exact base-two logarithmic coefficient. -/
theorem avl_height_log {t : TreeHT α} (h : avl t) :
    (height t : ℝ) ≤ 1 / Real.logb 2 phi * Real.logb 2 (size1 t) := by
  have hp := phi_bounds.1
  have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hp
  have hb : phi ^ height t ≤ (size1 t : ℝ) :=
    (phi_pow_le_fib _).trans (Nat.cast_le.mpr (fib_le_size1 h))
  have hh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (pow_pos (lt_trans zero_lt_one hp) _) hb
  rw [Real.logb_pow] at hh
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hl]
  exact hh

/-! ## 9.2 Height-based rebalancing -/

def balL (m : ℕ) (ab : TreeHT α) (c : α) (d : TreeHT α) : TreeHT α :=
  if ht ab = ht d + m + 1 then
    match ab with
    | leaf => node ab c d
    | .node a x b =>
      if ht b ≤ ht a then node a x.1 (node b c d)
      else match b with
        | leaf => node ab c d
        | .node p y q => node (node a x.1 p) y.1 (node q c d)
  else node ab c d

def balR (m : ℕ) (a : TreeHT α) (x : α) (bd : TreeHT α) : TreeHT α :=
  if ht bd = ht a + m + 1 then
    match bd with
    | leaf => node a x bd
    | .node b z d =>
      if ht b ≤ ht d then node (node a x b) z.1 d
      else match b with
        | leaf => node a x bd
        | .node p y q => node (node a x p) y.1 (node q z.1 d)
  else node a x bd

/-- A left-heavy rebuild either retains the provisional height or loses one
level in the rotation. The second alternative identifies the excess side. -/
theorem balL_spec {l r : TreeHT α} (a : α) (hm : 1 ≤ m)
    (hl : valid m l) (hr : valid m r) (dl : height l ≤ height r + m + 1)
    (dr : height r ≤ height l + m) :
    valid m (balL m l a r) ∧ (height (balL m l a r) = max (height l) (height r) + 1 ∨
      height l = height r + m + 1 ∧ height (balL m l a r) = height l) := by
  unfold balL
  rw [ht_correct hl, ht_correct hr]
  split
  · next he =>
    cases l with
    | leaf => simp only [height] at he; omega
    | node a₁ x b =>
      rw [height] at he
      obtain ⟨d₁, d₂, _, ha, hb⟩ := hl
      simp only [ht_correct hb, ht_correct ha]
      split
      · have hb' := node_valid a hb hr (by omega) (by omega)
        refine ⟨node_valid x.1 ha hb' ?_ ?_, ?_⟩ <;> simp only [node_height, height] <;> omega
      · cases b with
        | leaf => simp only [height] at *; omega
        | node p y q =>
          obtain ⟨dp, dq, _, hp, hq⟩ := hb
          simp only [height] at *
          have hl' := node_valid x.1 ha hp (by omega) (by omega)
          have hr' := node_valid a hq hr (by omega) (by omega)
          refine ⟨node_valid y.1 hl' hr' ?_ ?_, ?_⟩ <;> simp only [node_height] <;> omega
  · exact ⟨node_valid a hl hr (by omega) dr, Or.inl rfl⟩

theorem balR_spec {l r : TreeHT α} (a : α) (hm : 1 ≤ m)
    (hl : valid m l) (hr : valid m r) (dl : height l ≤ height r + m)
    (dr : height r ≤ height l + m + 1) :
    valid m (balR m l a r) ∧ (height (balR m l a r) = max (height l) (height r) + 1 ∨
      height r = height l + m + 1 ∧ height (balR m l a r) = height r) := by
  unfold balR
  rw [ht_correct hl, ht_correct hr]
  split
  · next he =>
    cases r with
    | leaf => simp only [height] at he; omega
    | node b z d =>
      rw [height] at he
      obtain ⟨d₁, d₂, _, hb, hd⟩ := hr
      simp only [ht_correct hb, ht_correct hd]
      split
      · have hb' := node_valid a hl hb (by omega) (by omega)
        refine ⟨node_valid z.1 hb' hd ?_ ?_, ?_⟩ <;> simp only [node_height, height] <;> omega
      · cases b with
        | leaf => simp only [height] at *; omega
        | node p y q =>
          obtain ⟨dp, dq, _, hp, hq⟩ := hb
          simp only [height] at *
          have hl' := node_valid a hl hp (by omega) (by omega)
          have hr' := node_valid z.1 hq hd (by omega) (by omega)
          refine ⟨node_valid y.1 hl' hr' ?_ ?_, ?_⟩ <;> simp only [node_height] <;> omega
  · exact ⟨node_valid a hl hr dl (by omega), Or.inl rfl⟩

def insertM [LinearOrder α] (m : ℕ) (x : α) : TreeHT α → TreeHT α
  | leaf => node leaf x leaf
  | .node l p r =>
    if x < p.1 then balL m (insertM m x l) p.1 r
    else if p.1 < x then balR m l p.1 (insertM m x r)
    else .node l p r

/-- An empty tree has no maximum. A nonempty one returns a residual tree and a key. -/
def split_max (m : ℕ) : TreeHT α → Option (TreeHT α × α)
  | leaf => none
  | .node l p r =>
    match split_max m r with
    | none => some (l, p.1)
    | some (r', b) => some (balL m l p.1 r', b)

def deleteM [LinearOrder α] (m : ℕ) (x : α) : TreeHT α → TreeHT α
  | leaf => leaf
  | .node l p r =>
    if x < p.1 then balR m (deleteM m x l) p.1 r
    else if p.1 < x then balL m l p.1 (deleteM m x r)
    else match split_max m l with
      | none => r
      | some (l', b) => balR m l' b r

theorem insertM_spec [LinearOrder α] (hm : 1 ≤ m) (x : α) {t : TreeHT α}
    (h : valid m t) : valid m (insertM m x t) ∧
    (height (insertM m x t) = height t ∨ height (insertM m x t) = height t + 1) := by
  induction t with
  | leaf =>
    rw [insertM]
    exact ⟨node_valid x trivial trivial (Nat.le_add_right _ m) (Nat.le_add_right _ m), Or.inr rfl⟩
  | node l p r il ir =>
    rw [insertM, height]
    obtain ⟨dl, dr, hp, hl, hr⟩ := h
    split
    · obtain ⟨vl, el⟩ := il hl
      obtain ⟨v, e⟩ := balL_spec p.1 hm vl hr (by omega) (by omega)
      exact ⟨v, by omega⟩
    · split
      · obtain ⟨vr, er⟩ := ir hr
        obtain ⟨v, e⟩ := balR_spec p.1 hm hl vr (by omega) (by omega)
        exact ⟨v, by omega⟩
      · exact ⟨⟨dl, dr, hp, hl, hr⟩, Or.inl rfl⟩

theorem split_max_spec (hm : 1 ≤ m) {t : TreeHT α} (h : valid m t) :
    match split_max m t with
    | none => t = leaf
    | some (t', _) => valid m t' ∧ (height t = height t' ∨ height t = height t' + 1) := by
  induction t with
  | leaf => rfl
  | node l p r _ ir =>
    obtain ⟨dl, dr, hp, hl, hr⟩ := h
    specialize ir hr
    rw [split_max]
    cases he : split_max m r with
    | none =>
      rw [he] at ir
      change r = leaf at ir
      subst r
      exact ⟨hl, Or.inr (by simp [height])⟩
    | some q =>
      rcases q with ⟨r', b⟩
      rw [he] at ir
      obtain ⟨vr, er⟩ := ir
      obtain ⟨v, e⟩ := balL_spec p.1 hm hl vr (by omega) (by omega)
      exact ⟨v, by rw [height]; omega⟩

theorem deleteM_spec [LinearOrder α] (hm : 1 ≤ m) (x : α) {t : TreeHT α} (h : valid m t) :
    valid m (deleteM m x t) ∧
    (height t = height (deleteM m x t) ∨ height t = height (deleteM m x t) + 1) := by
  induction t with
  | leaf => exact ⟨trivial, Or.inl rfl⟩
  | node l p r il ir =>
    rw [deleteM, height]
    obtain ⟨dl, dr, hp, hl, hr⟩ := h
    split
    · obtain ⟨vl, el⟩ := il hl
      obtain ⟨v, e⟩ := balR_spec p.1 hm vl hr (by omega) (by omega)
      exact ⟨v, by omega⟩
    · split
      · obtain ⟨vr, er⟩ := ir hr
        obtain ⟨v, e⟩ := balL_spec p.1 hm hl vr (by omega) (by omega)
        exact ⟨v, by omega⟩
      · have hs := split_max_spec hm hl
        cases he : split_max m l with
        | none =>
          rw [he] at hs
          change l = leaf at hs
          subst l
          exact ⟨hr, Or.inr (by simp [height])⟩
        | some q =>
          rcases q with ⟨l', b⟩
          rw [he] at hs
          obtain ⟨vl, el⟩ := hs
          obtain ⟨v, e⟩ := balR_spec b hm vl hr (by omega) (by omega)
          dsimp only
          exact ⟨v, by omega⟩

def insert [LinearOrder α] : α → TreeHT α → TreeHT α := insertM 1
def delete [LinearOrder α] : α → TreeHT α → TreeHT α := deleteM 1

/-- Theorem 9.4. -/
theorem insert_spec [LinearOrder α] (x : α) {t : TreeHT α} (h : avl t) :
    avl (insert x t) ∧ (height (insert x t) = height t ∨ height (insert x t) = height t + 1) :=
  insertM_spec le_rfl x h

/-- Theorem 9.5. -/
theorem delete_spec [LinearOrder α] (x : α) {t : TreeHT α} (h : avl t) :
    avl (delete x t) ∧ (height t = height (delete x t) ∨ height t = height (delete x t) + 1) :=
  deleteM_spec le_rfl x h

/-! ## 9.3 Exercises -/

/-- Exercise 9.1. Every two levels at least double the leaf lower bound. -/
theorem power_le_fib (n : ℕ) : 2 ^ (n / 2) ≤ Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n hn _ =>
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, Nat.pow_succ, Nat.mul_two,
      Nat.fib_add_two (n := n + 2)]
    exact Nat.add_le_add hn (hn.trans Nat.fib_le_fib_succ)

theorem power_le_size1 {t : TreeHT α} (h : avl t) :
    2 ^ (height t / 2) ≤ size1 t := (power_le_fib _).trans (fib_le_size1 h)

theorem height_le_twice_log {t : TreeHT α} (h : avl t) :
    (height t : ℝ) ≤ 2 * Real.logb 2 (size1 t) := by
  have hp := phi_bounds.1
  have hb : phi ^ height t ≤ (size1 t : ℝ) :=
    (phi_pow_le_fib _).trans (Nat.cast_le.mpr (fib_le_size1 h))
  have hs : (2 : ℝ) ^ height t ≤ (size1 t : ℝ) ^ 2 := by
    calc
      _ ≤ (phi ^ 2) ^ height t := pow_le_pow_left₀ (by norm_num) (by rw [phi_sq]; linarith) _
      _ = (phi ^ height t) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ _ := pow_le_pow_left₀ (pow_pos (lt_trans zero_lt_one hp) _).le hb _
  have hx := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (pow_pos (by norm_num : (0 : ℝ) < 2) _) hs
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hx
  simpa using hx

/-- Exercise 9.2. The annotation-free shape invariant. -/
def avl0 : BinaryTrees.Tree α → Prop
  | leaf => True
  | .node l _ r => height l ≤ height r + 1 ∧ height r ≤ height l + 1 ∧ avl0 l ∧ avl0 r

def fibt : ℕ → BinaryTrees.Tree Unit
  | 0 => leaf
  | 1 => .node leaf () leaf
  | n + 2 => .node (fibt (n+1)) () (fibt n)

theorem fibt_spec (n : ℕ) :
    avl0 (fibt n) ∧ height (fibt n) = n ∧ size1 (fibt n) = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨trivial, rfl, rfl⟩
  | one => exact ⟨⟨by decide, by decide, trivial, trivial⟩, rfl, rfl⟩
  | more n ih jh =>
    rw [fibt, avl0, height, size1, ih.2.1, ih.2.2, jh.2.1, jh.2.2,
      Nat.fib_add_two (n := n+2)]
    exact ⟨⟨le_rfl, by omega, jh.1, ih.1⟩, by omega, by rw [Nat.add_comm]⟩

theorem fibt_minimal {t : TreeHT α} (h : avl t) : size1 (fibt (height t)) ≤ size1 t := by
  rw [(fibt_spec _).2.2]
  exact fib_le_size1 h

/-- Exercise 9.3. -/
theorem acomplete_avl0 {t : BinaryTrees.Tree α} (h : acomplete t) : avl0 t := by
  induction t with
  | leaf => trivial
  | node l x r il ir =>
    obtain ⟨hl, hr, dl, dr, _⟩ := (acomplete_node_iff l r x).mp h
    exact ⟨dl, dr, il hl, ir hr⟩

/-! Exercise 9.4 is the general case of insertM_spec and deleteM_spec above.
Exercise 9.5 uses one linear pass to balance and a second linear pass to cache heights. -/

def annotate : BinaryTrees.Tree α → TreeHT α
  | leaf => leaf
  | .node l a r => node (annotate l) a (annotate r)

theorem annotate_height (t : BinaryTrees.Tree α) : height (annotate t) = height t := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => rw [annotate, node_height, height, il, ir]

theorem annotate_avl {t : BinaryTrees.Tree α} (h : avl0 t) : avl (annotate t) := by
  induction t with
  | leaf => trivial
  | node l a r il ir =>
    rw [annotate]
    apply node_valid a (il h.2.2.1) (ir h.2.2.2)
    · rw [annotate_height, annotate_height]; exact h.1
    · rw [annotate_height, annotate_height]; exact h.2.1

theorem annotate_inorder (t : BinaryTrees.Tree α) : aug_inorder (annotate t) = inorder t := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => simp [annotate, node, aug_inorder, inorder, il, ir]

def avl_of_list (xs : List α) : TreeHT α := annotate (balance_list xs)

theorem avl_of_list_spec (xs : List α) :
    aug_inorder (avl_of_list xs) = xs ∧ avl (avl_of_list xs) :=
  ⟨(annotate_inorder _).trans (balance_list_inorder _),
    annotate_avl (acomplete_avl0 (balance_list_acomplete _))⟩

/-! ## 9.4 Balance-factor implementation -/

namespace Factor

inductive Tag where
  | Lh | Bal | Rh
  deriving DecidableEq, Repr

open Tag

abbrev T (α : Type u) := BinaryTrees.Tree (α × Tag)

def fits : Tag → ℕ → ℕ → Prop
  | Lh, l, r => l = r + 1
  | Bal, l, r => l = r
  | Rh, l, r => r = l + 1

def avl : T α → Prop
  | leaf => True
  | .node l p r => fits p.2 (height l) (height r) ∧ avl l ∧ avl r

def is_bal : T α → Bool
  | leaf => false
  | .node _ p _ => decide (p.2 = Bal)

def empty : T α → Bool
  | leaf => true
  | .node _ _ _ => false

def incr (s : T α) (t : T β) := empty s || (is_bal s && !is_bal t)
def decr (s : T α) (t : T β) := !empty s && (empty t || (!is_bal s && is_bal t))

def rot2 (a : T α) (x : α) (b : T α) (z : α) (c : T α) : T α :=
  match b with
  | leaf => .node a (x, Bal) (.node leaf (z, Bal) c)
  | .node p y q =>
    let b₁ := if y.2 = Rh then Lh else Bal
    let b₂ := if y.2 = Lh then Rh else Bal
    .node (.node a (x, b₁) p) (y.1, Bal) (.node q (z, b₂) c)

def balL (ab : T α) (z : α) (bc : Tag) (c : T α) : T α :=
  match bc with
  | Lh =>
    match ab with
    | leaf => .node leaf (z, Bal) c
    | .node a (x, Lh) b => .node a (x, Bal) (.node b (z, Bal) c)
    | .node a (x, Bal) b => .node a (x, Rh) (.node b (z, Lh) c)
    | .node a (x, Rh) b => rot2 a x b z c
  | Bal => .node ab (z, Lh) c
  | Rh => .node ab (z, Bal) c

def balR (a : T α) (x : α) (ba : Tag) (bc : T α) : T α :=
  match ba with
  | Lh => .node a (x, Bal) bc
  | Bal => .node a (x, Rh) bc
  | Rh =>
    match bc with
    | leaf => .node a (x, Bal) leaf
    | .node b (z, Lh) c => rot2 a x b z c
    | .node b (z, Bal) c => .node (.node a (x, Rh) b) (z, Lh) c
    | .node b (z, Rh) c => .node (.node a (x, Bal) b) (z, Bal) c

/-- A single rotation contract serves both changes to the children.
The first equation is for deletion in the opposite child. The second is
for insertion in the heavy child, which can grow into a balanced tree
only when it was previously empty. -/
def Rebuilt (b : Tag) (heavy light out : T α) : Prop :=
  avl out ∧ empty out = false ∧
  max (height heavy) (height light + 1) + 1 =
    height out + (if !decide (b = Bal) && is_bal out then 1 else 0) ∧
  ((is_bal heavy = true → height heavy ≤ 1) →
    height out = max (height heavy - 1) (height light) + 1 +
      (if decide (b = Bal) && !is_bal out then 1 else 0))

theorem balL_rebuilt {l r : T α} (z : α) {b : Tag} (hl : avl l) (hr : avl r)
    (h : fits b (height l) (height r + 1)) : Rebuilt b l r (balL l z b r) := by
  cases b with
  | Bal | Rh =>
    simp [Rebuilt, balL, empty, is_bal, avl, hl, hr, height, fits] at h ⊢
    all_goals omega
  | Lh =>
    cases l with
    | leaf => simp [fits, height] at h
    | node a x c =>
      obtain ⟨x, b⟩ := x
      obtain ⟨hx, ha, hc⟩ := hl
      cases b with
      | Lh | Bal =>
        simp [Rebuilt, balL, empty, is_bal, avl, ha, hc, hr, height, fits] at hx h ⊢
        all_goals omega
      | Rh =>
        cases c with
        | leaf => simp [fits, height] at hx
        | node p y q =>
          obtain ⟨y, b'⟩ := y
          obtain ⟨hy, hp, hq⟩ := hc
          cases b' <;>
            simp [Rebuilt, balL, rot2, empty, is_bal, avl, ha, hp, hq, hr, height, fits] at hy hx h ⊢
          all_goals omega

theorem balR_rebuilt {l r : T α} (x : α) {b : Tag} (hl : avl l) (hr : avl r)
    (h : fits b (height l + 1) (height r)) : Rebuilt b r l (balR l x b r) := by
  cases b with
  | Bal | Lh =>
    simp [Rebuilt, balR, empty, is_bal, avl, hl, hr, height, fits] at h ⊢
    all_goals omega
  | Rh =>
    cases r with
    | leaf => simp [fits, height] at h
    | node c z d =>
      obtain ⟨z, b⟩ := z
      obtain ⟨hz, hc, hd⟩ := hr
      cases b with
      | Rh | Bal =>
        simp [Rebuilt, balR, empty, is_bal, avl, hl, hc, hd, height, fits] at hz h ⊢
        all_goals omega
      | Lh =>
        cases c with
        | leaf => simp [fits, height] at hz
        | node p y q =>
          obtain ⟨y, b'⟩ := y
          obtain ⟨hy, hp, hq⟩ := hc
          cases b' <;>
            simp [Rebuilt, balR, rot2, empty, is_bal, avl, hl, hp, hq, hd, height, fits] at hy hz h ⊢
          all_goals omega

def Grow (s t : T α) : Prop :=
  avl t ∧ height t = height s + (if incr s t then 1 else 0)

def Shrink (s t : T α) : Prop :=
  avl t ∧ height s = height t + (if decr s t then 1 else 0)

theorem grow_self {l r : T α} {p : α × Tag} (h : avl (.node l p r)) :
    Grow (.node l p r) (.node l p r) := by
  refine ⟨h, ?_⟩
  simp [incr, empty]

theorem grow_to_balanced {s t : T α} (g : Grow s t) (h : incr s t = true)
    (ht : is_bal t = true) : height t ≤ 1 := by
  have he : empty s = true := by simpa [incr, ht] using h
  have hh := g.2
  cases s with
  | leaf => simp [h, height] at hh; omega
  | node _ _ _ => contradiction

def growL (l l' : T α) (a : α) (b : Tag) (r : T α) : T α :=
  if incr l l' then balL l' a b r else .node l' (a, b) r

def growR (l : T α) (a : α) (b : Tag) (r r' : T α) : T α :=
  if incr r r' then balR l a b r' else .node l (a, b) r'

theorem growL_spec {l l' r : T α} {a : α} {b : Tag}
    (h : avl (.node l (a,b) r)) (g : Grow l l') :
    Grow (.node l (a,b) r) (growL l l' a b r) := by
  obtain ⟨hf, _, hr⟩ := h
  have hh := g.2
  unfold growL
  split
  · next hi =>
    rw [if_pos hi] at hh
    have hc : fits b (height l') (height r + 1) := by
      cases b <;> simp only [fits] at hf ⊢ <;> omega
    obtain ⟨v, _, _, h'⟩ := balL_rebuilt a g.1 hr hc
    refine ⟨v, ?_⟩
    specialize h' (grow_to_balanced g hi)
    rw [show height l' - 1 = height l by omega] at h'
    simpa [incr, empty, is_bal, height] using h'
  · next hi =>
    simp [hi] at hh
    refine ⟨⟨by rw [hh]; exact hf, g.1, hr⟩, ?_⟩
    simp [incr, empty, is_bal, height, hh]

theorem growR_spec {l r r' : T α} {a : α} {b : Tag}
    (h : avl (.node l (a,b) r)) (g : Grow r r') :
    Grow (.node l (a,b) r) (growR l a b r r') := by
  obtain ⟨hf, hl, _⟩ := h
  have hh := g.2
  unfold growR
  split
  · next hi =>
    rw [if_pos hi] at hh
    have hc : fits b (height l + 1) (height r') := by
      cases b <;> simp only [fits] at hf ⊢ <;> omega
    obtain ⟨v, _, _, h'⟩ := balR_rebuilt a hl g.1 hc
    refine ⟨v, ?_⟩
    specialize h' (grow_to_balanced g hi)
    rw [show height r' - 1 = height r by omega, max_comm] at h'
    simpa [incr, empty, is_bal, height] using h'
  · next hi =>
    simp [hi] at hh
    refine ⟨⟨by rw [hh]; exact hf, hl, g.1⟩, ?_⟩
    simp [incr, empty, is_bal, height, hh]

def insert [LinearOrder α] (x : α) : T α → T α
  | leaf => .node leaf (x, Bal) leaf
  | .node l (a,b) r =>
    if x < a then growL l (insert x l) a b r
    else if a < x then growR l a b r (insert x r)
    else .node l (a,b) r

/-- Theorem 9.6. -/
theorem insert_spec [LinearOrder α] (x : α) {t : T α} (h : avl t) :
    avl (insert x t) ∧ height (insert x t) = height t + (if incr t (insert x t) then 1 else 0) := by
  induction t with
  | leaf => exact ⟨⟨rfl, trivial, trivial⟩, rfl⟩
  | node l p r il ir =>
    obtain ⟨a,b⟩ := p
    rw [insert]
    split
    · exact growL_spec h (il h.2.1)
    · split
      · exact growR_spec h (ir h.2.2)
      · exact grow_self h

def shrinkL (l l' : T α) (a : α) (b : Tag) (r : T α) : T α :=
  if decr l l' then balR l' a b r else .node l' (a,b) r

def shrinkR (l : T α) (a : α) (b : Tag) (r r' : T α) : T α :=
  if decr r r' then balL l a b r' else .node l (a,b) r'

theorem shrinkL_spec {l l' r : T α} {a : α} {b : Tag} (a' : α)
    (h : avl (.node l (a,b) r)) (g : Shrink l l') :
    Shrink (.node l (a,b) r) (shrinkL l l' a' b r) := by
  obtain ⟨hf, _, hr⟩ := h
  have hh := g.2
  unfold shrinkL
  split
  · next hi =>
    rw [if_pos hi] at hh
    rw [hh] at hf
    obtain ⟨v, he, h', _⟩ := balR_rebuilt a' g.1 hr hf
    refine ⟨v, ?_⟩
    rw [max_comm] at h'
    rw [decr, he]
    simpa [empty, is_bal, height, hh] using h'
  · next hi =>
    simp [hi] at hh
    refine ⟨⟨by rw [← hh]; exact hf, g.1, hr⟩, ?_⟩
    simp [decr, empty, is_bal, height, hh]

theorem shrinkR_spec {l r r' : T α} {a : α} {b : Tag}
    (h : avl (.node l (a,b) r)) (g : Shrink r r') :
    Shrink (.node l (a,b) r) (shrinkR l a b r r') := by
  obtain ⟨hf, hl, _⟩ := h
  have hh := g.2
  unfold shrinkR
  split
  · next hi =>
    rw [if_pos hi] at hh
    rw [hh] at hf
    obtain ⟨v, he, h', _⟩ := balL_rebuilt a hl g.1 hf
    refine ⟨v, ?_⟩
    rw [decr, he]
    simpa [empty, is_bal, height, hh] using h'
  · next hi =>
    simp [hi] at hh
    refine ⟨⟨by rw [← hh]; exact hf, hl, g.1⟩, ?_⟩
    simp [decr, empty, is_bal, height, hh]

theorem shrink_leaf_right {l : T α} {a : α} {b : Tag} (h : avl (.node l (a,b) leaf)) :
    Shrink (.node l (a,b) leaf) l := by
  obtain ⟨hb, hl, _⟩ := h
  refine ⟨hl, ?_⟩
  cases l with
  | leaf => simp [decr, empty, height]
  | node l p r =>
    obtain ⟨_, c⟩ := p
    have hc := hl.1
    cases b <;> cases c <;>
      simp [decr, empty, is_bal, height, fits] at hb hc ⊢
    all_goals omega

theorem shrink_leaf_left {r : T α} {a : α} {b : Tag} (h : avl (.node leaf (a,b) r)) :
    Shrink (.node leaf (a,b) r) r := by
  obtain ⟨hb, _, hr⟩ := h
  refine ⟨hr, ?_⟩
  cases r with
  | leaf => simp [decr, empty, height]
  | node l p r =>
    obtain ⟨_, c⟩ := p
    have hc := hr.1
    cases b <;> cases c <;>
      simp [decr, empty, is_bal, height, fits] at hb hc ⊢
    all_goals omega

def split_max : T α → Option (T α × α)
  | leaf => none
  | .node l (a,b) r =>
    match split_max r with
    | none => some (l, a)
    | some (r', x) => some (shrinkR l a b r r', x)

theorem split_max_spec {t : T α} (h : avl t) :
    match split_max t with
    | none => t = leaf
    | some (t', _) => Shrink t t' := by
  induction t with
  | leaf => rfl
  | node l p r _ ir =>
    obtain ⟨a,b⟩ := p
    specialize ir h.2.2
    rw [split_max]
    cases he : split_max r with
    | none =>
      rw [he] at ir
      change r = leaf at ir
      subst r
      exact shrink_leaf_right h
    | some q =>
      obtain ⟨r', x⟩ := q
      rw [he] at ir
      exact shrinkR_spec h (r' := r') ir

def delete [LinearOrder α] (x : α) : T α → T α
  | leaf => leaf
  | .node l (a,b) r =>
    if x < a then shrinkL l (delete x l) a b r
    else if a < x then shrinkR l a b r (delete x r)
    else match split_max l with
      | none => r
      | some (l', y) => shrinkL l l' y b r

/-- Theorem 9.7. -/
theorem delete_spec [LinearOrder α] (x : α) {t : T α} (h : avl t) :
    avl (delete x t) ∧ height t = height (delete x t) + (if decr t (delete x t) then 1 else 0) := by
  induction t with
  | leaf => exact ⟨trivial, rfl⟩
  | node l p r il ir =>
    obtain ⟨a,b⟩ := p
    rw [delete]
    split
    · exact shrinkL_spec a h (il h.2.1)
    · split
      · exact shrinkR_spec h (ir h.2.2)
      · have hs := split_max_spec h.2.1
        cases he : split_max l with
        | none =>
          rw [he] at hs
          change l = leaf at hs
          subst l
          exact shrink_leaf_left h
        | some q =>
          obtain ⟨l', y⟩ := q
          rw [he] at hs
          exact shrinkL_spec (l' := l') y h hs

/-! ### Exercise 9.6. Convert balance factors to height fields. -/

def debal : T α → TreeHT α
  | leaf => leaf
  | .node l p r => .node (debal l) (p.1, max (height l) (height r) + 1) (debal r)

def debal2 : T α → TreeHT α
  | leaf => leaf
  | .node l p r => node (debal2 l) p.1 (debal2 r)

theorem debal_height (t : T α) : height (debal t) = height t := by
  induction t with
  | leaf => rfl
  | node _ _ _ il ir => simp [debal, height, il, ir]

theorem debal_valid {t : T α} (h : avl t) : AVL.avl (debal t) := by
  induction t with
  | leaf => trivial
  | node l p r il ir =>
    obtain ⟨a,b⟩ := p
    obtain ⟨hf, hl, hr⟩ := h
    refine ⟨?_, ?_, ?_, il hl, ir hr⟩
    all_goals cases b <;> simp only [fits, debal_height] at hf ⊢ <;> omega

theorem debal_ht (t : T α) : ht (debal t) = height t := by cases t <;> rfl

theorem debal2_eq (t : T α) : debal2 t = debal t := by
  induction t with
  | leaf => rfl
  | node l p r il ir => simp [debal2, node, il, ir, debal_ht, debal]

/-! ### Exercise 9.7. Balance encoded by the constructor

All algorithmic operations below manipulate four-constructor trees directly.
The expansion function is used only to state and prove the simulation. -/

inductive Tree4 (α : Type u) where
  | leaf
  | left (l : Tree4 α) (a : α) (r : Tree4 α)
  | even (l : Tree4 α) (a : α) (r : Tree4 α)
  | right (l : Tree4 α) (a : α) (r : Tree4 α)

namespace Tree4

def make (l : Tree4 α) (a : α) (b : Tag) (r : Tree4 α) : Tree4 α :=
  match b with
  | Lh => .left l a r
  | Bal => .even l a r
  | Rh => .right l a r

def expand : Tree4 α → T α
  | .leaf => .leaf
  | .left l a r => .node l.expand (a, Lh) r.expand
  | .even l a r => .node l.expand (a, Bal) r.expand
  | .right l a r => .node l.expand (a, Rh) r.expand

theorem expand_make (l : Tree4 α) (a : α) (b : Tag) (r : Tree4 α) :
    (make l a b r).expand = .node l.expand (a,b) r.expand := by cases b <;> rfl

def invariant (t : Tree4 α) : Prop := avl t.expand

def level (t : Tree4 α) : ℕ := height t.expand

def isEmpty : Tree4 α → Bool
  | .leaf => true
  | _ => false

def isBal : Tree4 α → Bool
  | .even _ _ _ => true
  | _ => false

def grows (s t : Tree4 α) := s.isEmpty || (s.isBal && !t.isBal)
def shrinks (s t : Tree4 α) := !s.isEmpty && (t.isEmpty || (!s.isBal && t.isBal))

theorem grows_eq (s t : Tree4 α) : s.grows t = incr s.expand t.expand := by
  cases s <;> cases t <;> rfl

theorem shrinks_eq (s t : Tree4 α) : s.shrinks t = decr s.expand t.expand := by
  cases s <;> cases t <;> rfl

def double (a : Tree4 α) (x : α) (b : Tree4 α) (z : α) (c : Tree4 α) : Tree4 α :=
  match b with
  | .leaf => .even a x (.even .leaf z c)
  | .left p y q => .even (.even a x p) y (.right q z c)
  | .even p y q => .even (.even a x p) y (.even q z c)
  | .right p y q => .even (.left a x p) y (.even q z c)

def leftFix (ab : Tree4 α) (z : α) (bc : Tag) (c : Tree4 α) : Tree4 α :=
  match bc with
  | Lh =>
    match ab with
    | .leaf => .even .leaf z c
    | .left a x b => .even a x (.even b z c)
    | .even a x b => .right a x (.left b z c)
    | .right a x b => double a x b z c
  | Bal => .left ab z c
  | Rh => .even ab z c

def rightFix (a : Tree4 α) (x : α) (ba : Tag) (bc : Tree4 α) : Tree4 α :=
  match ba with
  | Lh => .even a x bc
  | Bal => .right a x bc
  | Rh =>
    match bc with
    | .leaf => .even a x .leaf
    | .left b z c => double a x b z c
    | .even b z c => .left (.right a x b) z c
    | .right b z c => .even (.even a x b) z c

theorem expand_double (a b c : Tree4 α) (x z : α) :
    (double a x b z c).expand = rot2 a.expand x b.expand z c.expand := by cases b <;> rfl

theorem expand_leftFix (l r : Tree4 α) (a : α) (b : Tag) :
    (leftFix l a b r).expand = balL l.expand a b r.expand := by
  cases b <;> cases l <;> first | rfl | exact expand_double _ _ _ _ _

theorem expand_rightFix (l r : Tree4 α) (a : α) (b : Tag) :
    (rightFix l a b r).expand = balR l.expand a b r.expand := by
  cases b <;> cases r <;> first | rfl | exact expand_double _ _ _ _ _

def addRoot [LinearOrder α] (x : α) (l : Tree4 α) (a : α) (b : Tag) (r : Tree4 α)
    (il ir : Unit → Tree4 α) : Tree4 α :=
  if x < a then
    let l' := il ()
    if grows l l' then leftFix l' a b r else make l' a b r
  else if a < x then
    let r' := ir ()
    if grows r r' then rightFix l a b r' else make l a b r'
  else make l a b r

def add [LinearOrder α] (x : α) : Tree4 α → Tree4 α
  | .leaf => .even .leaf x .leaf
  | .left l a r => addRoot x l a Lh r (fun _ => add x l) (fun _ => add x r)
  | .even l a r => addRoot x l a Bal r (fun _ => add x l) (fun _ => add x r)
  | .right l a r => addRoot x l a Rh r (fun _ => add x l) (fun _ => add x r)

theorem expand_add [LinearOrder α] (x : α) (t : Tree4 α) :
    (add x t).expand = insert x t.expand := by
  induction t with
  | leaf => rfl
  | left l a r il ir | even l a r il ir | right l a r il ir =>
    simp only [add, expand, addRoot, insert, growL, growR, apply_ite expand, grows_eq,
      expand_make, expand_leftFix, expand_rightFix, il, ir]

def cutRoot (l : Tree4 α) (a : α) (b : Tag) (r : Tree4 α) (q : Option (Tree4 α × α)) :
    Option (Tree4 α × α) :=
  match q with
  | none => some (l,a)
  | some (r', x) =>
    some ((if shrinks r r' then leftFix l a b r' else make l a b r'), x)

def cut : Tree4 α → Option (Tree4 α × α)
  | .leaf => none
  | .left l a r => cutRoot l a Lh r r.cut
  | .even l a r => cutRoot l a Bal r r.cut
  | .right l a r => cutRoot l a Rh r r.cut

def view (q : Tree4 α × α) := (q.1.expand, q.2)

theorem expand_cut (t : Tree4 α) : t.cut.map view = split_max t.expand := by
  induction t with
  | leaf => rfl
  | left l a r _ ir | even l a r _ ir | right l a r _ ir =>
    rw [cut, expand, split_max, ← ir]
    cases r.cut <;> simp [cutRoot, view, shrinkR, apply_ite expand, shrinks_eq, expand_make,
      expand_leftFix]

def removeRoot [LinearOrder α] (x : α) (l : Tree4 α) (a : α) (b : Tag) (r : Tree4 α)
    (dl dr : Unit → Tree4 α) : Tree4 α :=
  if x < a then
    let l' := dl ()
    if shrinks l l' then rightFix l' a b r else make l' a b r
  else if a < x then
    let r' := dr ()
    if shrinks r r' then leftFix l a b r' else make l a b r'
  else match l.cut with
    | none => r
    | some (l', y) => if shrinks l l' then rightFix l' y b r else make l' y b r

def remove [LinearOrder α] (x : α) : Tree4 α → Tree4 α
  | .leaf => .leaf
  | .left l a r => removeRoot x l a Lh r (fun _ => remove x l) (fun _ => remove x r)
  | .even l a r => removeRoot x l a Bal r (fun _ => remove x l) (fun _ => remove x r)
  | .right l a r => removeRoot x l a Rh r (fun _ => remove x l) (fun _ => remove x r)

theorem expand_remove [LinearOrder α] (x : α) (t : Tree4 α) :
    (remove x t).expand = delete x t.expand := by
  induction t with
  | leaf => rfl
  | left l a r il ir | even l a r il ir | right l a r il ir =>
    rw [remove, expand, delete, ← expand_cut l]
    unfold removeRoot
    cases l.cut <;> simp [view, shrinkL, shrinkR, apply_ite expand, shrinks_eq, expand_make,
      expand_leftFix, expand_rightFix, il, ir]

theorem add_spec [LinearOrder α] (x : α) {t : Tree4 α} (h : invariant t) :
    invariant (add x t) ∧ (add x t).level = t.level + (if grows t (add x t) then 1 else 0) := by
  rw [invariant, level, level, grows_eq, expand_add]
  exact insert_spec x h

theorem remove_spec [LinearOrder α] (x : α) {t : Tree4 α} (h : invariant t) :
    invariant (remove x t) ∧ t.level = (remove x t).level + (if shrinks t (remove x t) then 1 else 0) := by
  rw [invariant, level, level, shrinks_eq, expand_remove]
  exact delete_spec x h

end Tree4
end Factor
end FunctionalAlgorithms.AVL
