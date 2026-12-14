import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Knuth's root bounds for optimal binary search trees

Chapter 18, §18.5.3. We isolate the interval recurrence from the tree
representation. Intervals have inclusive integer endpoints. The inequality
also holds for adjacent intervals whose intersection is empty.
-/

namespace FunctionalAlgorithms.DynamicProgramming.OptimalBST

section
variable (W C : ℤ → ℤ → ℕ) (R : ℤ → ℤ → ℤ)
    (bound : ∀ i j k, i ≤ k → k ≤ j → C i j ≤ C i (k-1) + C (k+1) j + W i j)
    (root : ∀ i j, i ≤ j → i ≤ R i j ∧ R i j ≤ j ∧
      C i j = C i (R i j-1) + C (R i j+1) j + W i j)
    (best : ∀ i j k, i ≤ k → k ≤ j → R i j < k →
      C i j < C i (k-1) + C (k+1) j + W i j)
    (mono : ∀ a b c d, a ≤ b → b ≤ c → c ≤ d → W b c ≤ W a d)
    (quad : ∀ a b c d, a ≤ b → b ≤ c + 1 → c ≤ d →
      W a c + W b d = W a d + W b c)

include bound root mono quad in
/-- The interval optimum inherits the quadrangle inequality.
Use the outer root alone when it lies outside the intersection. Otherwise
combine the two optimal splits in increasing order and recurse on one side. -/
theorem cost_quadrangle (a b c d : ℤ) (hab : a ≤ b) (hbc : b ≤ c+1) (hcd : c ≤ d) :
    C a c + C b d ≤ C a d + C b c := by
  by_cases ha : a = b
  · subst b; omega
  by_cases hd : c = d
  · subst c; omega
  obtain ⟨hl,hu,he⟩ := root a d (by omega)
  by_cases h : R a d < b
  · have ih := cost_quadrangle (R a d + 1) b c d (by omega) hbc hcd
    have hc := bound a c (R a d) hl (by omega)
    have hw := mono a a c d le_rfl (by omega) hcd
    omega
  by_cases h' : c < R a d
  · have ih := cost_quadrangle a b c (R a d - 1) hab hbc (by omega)
    have hc := bound b d (R a d) (by omega) hu
    have hw := mono a b d d hab (by omega) le_rfl
    omega
  obtain ⟨hl',hu',he'⟩ := root b c (by omega)
  have hw := quad a b c d hab hbc hcd
  by_cases hxy : R a d ≤ R b c
  · have ih := cost_quadrangle (R a d + 1) (R b c + 1) c d (by omega) (by omega) hcd
    have hc := bound a c (R a d) hl (by omega)
    have hd' := bound b d (R b c) hl' (by omega)
    omega
  · have ih := cost_quadrangle a b (R b c - 1) (R a d - 1) hab (by omega) (by omega)
    have hc := bound a c (R b c) (by omega) hu'
    have hd' := bound b d (R a d) (by omega) hu
    omega
termination_by (d-a).toNat
decreasing_by all_goals omega

include bound root best mono quad in
/-- A tie is resolved by choosing the greatest optimal root. -/
theorem root_mono (i j : ℤ) (h : i < j) :
    R i (j-1) ≤ R i j ∧ R i j ≤ R (i+1) j := by
  obtain ⟨hl,hu,he⟩ := root i j (by omega)
  constructor
  · obtain ⟨hl',hu',he'⟩ := root i (j-1) (by omega)
    by_contra! hbad
    have hi := best i j (R i (j-1)) hl' (by omega) hbad
    have hj := bound i (j-1) (R i j) hl (by omega)
    have hc := cost_quadrangle W C R bound root mono quad
      (R i j + 1) (R i (j-1) + 1) (j-1) j (by omega) (by omega) (by omega)
    omega
  · obtain ⟨hl',hu',he'⟩ := root (i+1) j (by omega)
    by_contra! hbad
    have hi := best (i+1) j (R i j) (by omega) hu hbad
    have hj := bound i j (R (i+1) j) (by omega) hu'
    have hc := cost_quadrangle W C R bound root mono quad
      i (i+1) (R (i+1) j-1) (R i j-1) (by omega) (by omega) (by omega)
    omega
end

/-- Summing the widths on a fixed diagonal (p. 207). -/
theorem root_windows (R : ℤ → ℤ → ℤ) (d m : ℕ) :
    ∑ i ∈ Finset.range m, (R (i+1) (i+d) - R i (i+d-1) + 1) =
      R m (m+d-1) - R 0 (d-1) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ, show (m:ℤ)+1+d-1 = m+d by omega]
    omega

/-- A nonsingleton diagonal scans at most twice the largest index. -/
theorem root_windows_bound (R : ℤ → ℤ → ℤ)
    (valid : ∀ i j, i ≤ j → i ≤ R i j ∧ R i j ≤ j)
    (d n : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    ∑ i ∈ Finset.range (n-d+1), (R (i+1) (i+d) - R i (i+d-1) + 1) ≤ 2*(n:ℤ) := by
  rw [root_windows]
  have h₁ := (valid ((n-d+1 : ℕ):ℤ) (((n-d+1 : ℕ):ℤ)+d-1) (by omega)).2
  have h₂ := (valid 0 (d-1) (by omega)).1
  omega

/-- Adding the n nonsingleton diagonals gives a quadratic bound on the
number of candidate roots. No assumption on machine instruction costs is used. -/
theorem total_root_windows (R : ℤ → ℤ → ℤ)
    (valid : ∀ i j, i ≤ j → i ≤ R i j ∧ R i j ≤ j) (n : ℕ) :
    (∑ k ∈ Finset.range n, ∑ i ∈ Finset.range (n-(k+1)+1),
       (R (i+1) (i+((k+1:ℕ):ℤ)) - R i (i+((k+1:ℕ):ℤ)-1) + 1)) ≤ 2*(n:ℤ)^2 := by
  refine le_trans (Finset.sum_le_sum (g := fun _ => 2*(n:ℤ)) ?_) ?_
  · intro k hk
    exact root_windows_bound R valid (k+1) n (Nat.succ_pos _) (Finset.mem_range.mp hk)
  · simp [Finset.sum_const]
    nlinarith

end FunctionalAlgorithms.DynamicProgramming.OptimalBST
