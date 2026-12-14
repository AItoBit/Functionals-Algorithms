import BraunTrees

/-!
# Cost of repeated extensions and flexible-array operations
Chapter 11, §§11.3.2 and 11.4. One call counts as one step. The lower
bound counts only the last half of the successive insertion paths.
-/

namespace FunctionalAlgorithms.BraunTrees

open FunctionalAlgorithms.BinaryTrees
open BinaryTrees.Tree
local notation "Tree" => BinaryTrees.Tree
variable {α : Type*} {t : Tree α}

theorem extension_path (h : braun t) :
    Tpath t (size t + 1) = Nat.log 2 (size t + 1) + 1 := by
  induction t with
  | leaf => simp [size, Tpath]
  | node l x r il ir =>
    have := h.1
    rw [size, Tpath, if_neg (by omega),
      Nat.log_of_one_lt_of_le Nat.one_lt_two (show 2 ≤ size l + size r + 1 + 1 by omega)]
    split
    · rw [show (size l + size r + 1 + 1)/2 = size l + 1 by omega, il h.2.1, Nat.add_comm 1]
    · rw [show (size l + size r + 1 + 1)/2 = size r + 1 by omega, ir h.2.2, Nat.add_comm 1]

theorem Tadds_lower (xs : List α) (h : braun t) (k : ℕ) :
    min xs.length (size t + xs.length - k) * (Nat.log 2 k + 1) ≤ Tadds xs (size t) t := by
  induction xs generalizing t with
  | nil => simp [Tadds]
  | cons x xs ih =>
    obtain ⟨hb,hs⟩ := update1_spec h (size t + 1) x (by omega) le_rfl
    rw [max_eq_right (by omega)] at hs
    have hh := ih hb
    rw [hs] at hh
    rw [Tadds, extension_path h, List.length_cons]
    by_cases hk : k ≤ size t + 1
    · have hstep := Nat.log_mono_right (b := 2) hk
      have he : min (xs.length + 1) (size t + (xs.length + 1) - k) ≤
          min xs.length (size t + 1 + xs.length - k) + 1 := by omega
      apply le_trans (Nat.mul_le_mul_right _ he)
      rw [Nat.succ_mul]
      omega
    · have he : min (xs.length + 1) (size t + (xs.length + 1) - k) =
          min xs.length (size t + 1 + xs.length - k) := by omega
      rw [he]
      omega

/-- Two-sided Θ(n log n) estimate for building an array by repeated extension. -/
theorem Tarray_two_sided (xs : List α) (hn : 2 ≤ xs.length) :
    xs.length * Nat.log 2 xs.length ≤ 2 * Tadds xs 0 leaf ∧
    Tadds xs 0 leaf ≤ 5 * (xs.length * Nat.log 2 xs.length) := by
  constructor
  · have hl := Tadds_lower xs (t := leaf) trivial (xs.length / 2)
    rw [size, Nat.zero_add, min_eq_right (Nat.sub_le _ _),
      ← Nat.log_of_one_lt_of_le Nat.one_lt_two hn] at hl
    have he := Nat.mul_le_mul_right (Nat.log 2 xs.length)
      (show xs.length ≤ 2 * (xs.length - xs.length/2) by omega)
    rw [Nat.mul_assoc] at he
    omega
  · have hc : Nat.clog 2 (xs.length + 1) ≤ Nat.log 2 xs.length + 1 :=
      (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
        (Nat.lt_pow_succ_log_self Nat.one_lt_two xs.length)
    have hlog : 1 ≤ Nat.log 2 xs.length := Nat.le_log_of_pow_le Nat.one_lt_two hn
    have hm := Nat.mul_le_mul_left xs.length hc
    have hu := Tarray_bound xs
    nlinarith [Nat.mul_le_mul_left xs.length hlog]

/-- End operations at high indices follow Tpath. Low-end extension
follows the right spine. Low-end removal merges along one left spine. -/
def Tadd_lo : Tree α → ℕ
  | leaf => 1
  | node _ _ r => 1 + Tadd_lo r

def Tmerge : Tree α → ℕ
  | leaf => 1
  | node l _ _ => 1 + Tmerge l

def Tdel_lo : Tree α → ℕ
  | leaf => 1
  | node l _ _ => 1 + Tmerge l

theorem flex_cost (t : Tree α) :
    Tadd_lo t ≤ height t + 1 ∧ Tmerge t ≤ height t + 1 ∧ Tdel_lo t ≤ height t + 1 := by
  induction t with
  | leaf => exact ⟨le_rfl, le_rfl, le_rfl⟩
  | node l x r il ir =>
    rw [Tadd_lo, Tmerge, Tdel_lo, height]
    omega

theorem flex_log (h : braun t) :
    let limit := Nat.clog 2 (size t + 1) + 1
    Tadd_lo t ≤ limit ∧ Tdel_lo t ≤ limit ∧
      Tpath t (size t + 1) ≤ limit ∧ Tpath t (size t) ≤ limit := by
  have hf := flex_cost t
  rw [braun_height h, size1_eq] at hf
  exact ⟨hf.1, hf.2.2, Tpath_log h _, Tpath_log h _⟩

end FunctionalAlgorithms.BraunTrees
