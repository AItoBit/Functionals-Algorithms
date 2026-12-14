import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Chapter 19. Amortized analysis

*Functional Algorithms, Verified!* (April 4, 2021, pp. 209–212).
Time and potential are real-valued. A trace uses the result of each
call as the state of the next. The tree form extends the same accounting
to binary operations where each input is consumed once.
-/

namespace FunctionalAlgorithms.AmortizedAnalysis

variable {σ : Type*}

noncomputable section

/-- Equation (19.1). The difference can be negative, so subtraction must
not be truncated. -/
def amortized (Φ : σ → ℝ) (f : σ → σ) (T : σ → ℝ) (s : σ) : ℝ :=
  T s + Φ (f s) - Φ s

def amortized₂ (Φ : σ → ℝ) (f : σ → σ → σ) (T : σ → σ → ℝ) (s t : σ) : ℝ :=
  T s t + Φ (f s t) - (Φ s + Φ t)

theorem observer (Φ T : σ → ℝ) (s : σ) : amortized Φ id T s = T s := by
  simp [amortized]

/-- Telescoping along an arbitrary finite prefix. Operations may depend on
the index, so auxiliary arguments can be fixed separately at every step. -/
theorem telescope (Φ : σ → ℝ) (f : ℕ → σ → σ) (T : ℕ → σ → ℝ) (s : ℕ → σ)
    (n : ℕ) (step : ∀ i < n, s (i + 1) = f i (s i)) :
    ∑ i ∈ Finset.range n, amortized Φ (f i) (T i) (s i) =
      (∑ i ∈ Finset.range n, T i (s i)) + Φ (s n) - Φ (s 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih (fun i hi => step i (by omega)),
      Finset.sum_range_succ, amortized, ← step n (by omega)]
    linarith

theorem actual_le_charged (Φ : σ → ℝ) (f : ℕ → σ → σ) (T : ℕ → σ → ℝ) (s : ℕ → σ)
    (n : ℕ) (step : ∀ i < n, s (i + 1) = f i (s i))
    (start : Φ (s 0) = 0) (finish : 0 ≤ Φ (s n)) :
    ∑ i ∈ Finset.range n, T i (s i) ≤
      ∑ i ∈ Finset.range n, amortized Φ (f i) (T i) (s i) := by
  rw [telescope Φ f T s n step, start, sub_zero]
  exact le_add_of_nonneg_right finish

/-- A local invariant and a local amortized bound imply a bound for the
whole trace. No property of unreachable states is needed. -/
theorem trace_bound (I : σ → Prop) (Φ : σ → ℝ) (f : ℕ → σ → σ)
    (T u : ℕ → σ → ℝ) (s : ℕ → σ) (n : ℕ)
    (step : ∀ i < n, s (i + 1) = f i (s i)) (init : I (s 0)) (start : Φ (s 0) = 0)
    (preserve : ∀ i < n, ∀ t, I t → I (f i t))
    (nonneg : ∀ t, I t → 0 ≤ Φ t)
    (bound : ∀ i < n, ∀ t, I t → amortized Φ (f i) (T i) t ≤ u i t) :
    ∑ i ∈ Finset.range n, T i (s i) ≤ ∑ i ∈ Finset.range n, u i (s i) := by
  have inv : ∀ i ≤ n, I (s i) := by
    intro i hi
    induction i with
    | zero => exact init
    | succ i ih =>
      rw [step i hi]
      exact preserve i hi _ (ih (by omega))
  apply (actual_le_charged Φ f T s n step start (nonneg _ (inv n le_rfl))).trans
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  exact bound i h _ (inv i h.le)

/-- No shared subexpressions. Reusing an input must pay for its potential
each time it occurs. -/
inductive Plan (σ : Type*) where
  | initial (s : σ)
  | update (f : σ → σ) (T : σ → ℝ) (p : Plan σ)
  | combine (f : σ → σ → σ) (T : σ → σ → ℝ) (p q : Plan σ)

namespace Plan

def run : Plan σ → σ
  | initial s => s
  | update f _ p => f p.run
  | combine f _ p q => f p.run q.run

def actual : Plan σ → ℝ
  | initial _ => 0
  | update _ T p => p.actual + T p.run
  | combine _ T p q => p.actual + q.actual + T p.run q.run

def charged (Φ : σ → ℝ) : Plan σ → ℝ
  | initial s => Φ s
  | update f T p => p.charged Φ + amortized Φ f T p.run
  | combine f T p q => p.charged Φ + q.charged Φ + amortized₂ Φ f T p.run q.run

theorem accounting (Φ : σ → ℝ) (p : Plan σ) :
    p.charged Φ = p.actual + Φ p.run := by
  induction p with
  | initial s => simp [charged, actual, run]
  | update f T p ih =>
    rw [charged, actual, run, ih, amortized]; linarith
  | combine f T p q ip iq =>
    rw [charged, actual, run, ip, iq, amortized₂]; linarith

theorem actual_le (Φ : σ → ℝ) (hn : ∀ s, 0 ≤ Φ s) (p : Plan σ) :
    p.actual ≤ p.charged Φ := by
  rw [accounting]; exact le_add_of_nonneg_right (hn _)

end Plan
end

/-! ## 19.2.1 Binary counter, least significant bit first -/

abbrev Counter := List Bool

def incr : Counter → Counter
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incr bs

def value : Counter → ℕ
  | [] => 0
  | false :: bs => 2 * value bs
  | true :: bs => 2 * value bs + 1

theorem value_incr (bs : Counter) : value (incr bs) = value bs + 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b
    · rfl
    · rw [incr, value, value, ih]; omega

noncomputable section

def Tincr : Counter → ℝ
  | [] => 1
  | false :: _ => 1
  | true :: bs => Tincr bs + 1

def potential (bs : Counter) : ℝ := ((bs.filter id).length : ℝ)

theorem potential_nonneg (bs : Counter) : 0 ≤ potential bs := Nat.cast_nonneg _

theorem increment_charge (bs : Counter) :
    Tincr bs + potential (incr bs) - potential bs = 2 := by
  induction bs with
  | nil => simp [Tincr, potential, incr]; linarith
  | cons b bs ih =>
    cases b <;> simp [Tincr, incr, potential] at ih ⊢ <;> linarith

theorem worst_case (bs : Counter) : Tincr bs ≤ (bs.length : ℝ) + 1 := by
  induction bs with
  | nil => simp [Tincr]
  | cons b bs ih =>
    cases b <;> simp [Tincr] <;> linarith [Nat.cast_nonneg (α := ℝ) bs.length]

theorem all_ones_exact (k : ℕ) : Tincr (List.replicate k true) = (k : ℝ) + 1 := by
  induction k with
  | zero => simp [Tincr]
  | succ k ih => simp [List.replicate_succ, Tincr, ih]

/-- Reusing the same all-ones value pays the worst-case cost every time. -/
theorem repeated_cost (n k : ℕ) :
    ∑ _i ∈ Finset.range n, Tincr (List.replicate k true) = (n : ℝ) * (k + 1) := by
  simp [all_ones_exact]

theorem increments_exact (s : ℕ → Counter) (n : ℕ)
    (start : s 0 = []) (step : ∀ i < n, s (i + 1) = incr (s i)) :
    (∑ i ∈ Finset.range n, Tincr (s i)) + potential (s n) = 2 * n := by
  have h := telescope potential (fun _ => incr) (fun _ => Tincr) s n step
  have h₀ : potential (s 0) = 0 := by simp [start, potential]
  simpa [amortized, increment_charge, h₀, mul_comm] using h.symm

theorem increments_linear (s : ℕ → Counter) (n : ℕ)
    (start : s 0 = []) (step : ∀ i < n, s (i + 1) = incr (s i)) :
    ∑ i ∈ Finset.range n, Tincr (s i) ≤ 2 * n := by
  rw [← increments_exact s n start step]
  exact le_add_of_nonneg_right (potential_nonneg _)

end
end FunctionalAlgorithms.AmortizedAnalysis
