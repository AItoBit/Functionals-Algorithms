import Selection
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Positivity

/-!
# Selection costs

Chapter 3, §§3.4–3.5 and Appendix B.2. The counters use canonical steps.
We bound a recursive call by the envelope at *any* larger size. This avoids
silently assuming monotonicity of the recursively defined envelope.
-/
namespace FunctionalAlgorithms.Selection
open FunctionalAlgorithms.Sorting

variable {α : Type*}

/-- The two traversals of each chunk cost `min w n + 1` each. -/
def Tchop (w n : ℕ) : ℕ :=
  if w = 0 ∨ n = 0 then 1
  else 2 * (min w n + 1) + Tchop w (n - w)
termination_by n
decreasing_by omega

theorem Tchop_bound (w n : ℕ) : Tchop w n ≤ 5 * n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Tchop]
    split
    · omega
    · have := ih (n-w) (by omega)
      omega

variable [LinearOrder α]

/-- Indexing charges one unit per visited cons and one at the end. -/
def Tslow_select (k : ℕ) (xs : List α) :=
  Tisort xs + (min k (isort xs).length + 1) + 1

def Tslow_median (xs : List α) := Tslow_select ((xs.length - 1) / 2) xs + 1

theorem Tslow_bound (k : ℕ) (xs : List α) :
    Tslow_select k xs ≤ xs.length ^ 2 + 3 * xs.length + 3 := by
  rw [Tslow_select, length_isort]
  nlinarith [Tisort_bound xs, min_le_right k xs.length]

theorem Tslow_median_bound (xs : List α) :
    Tslow_median xs ≤ xs.length ^ 2 + 3 * xs.length + 4 :=
  Nat.succ_le_succ (Tslow_bound _ _)

def TmapMedian : List (List α) → ℕ
  | [] => 1
  | xs :: xss => Tslow_median xs + TmapMedian xss + 1

theorem TmapMedian_bound (xss : List (List α)) (h : ∀ xs ∈ xss, xs.length ≤ 5) :
    TmapMedian xss ≤ 45 * xss.length + 1 := by
  induction xss with
  | nil => simp [TmapMedian]
  | cons xs xss ih =>
    obtain ⟨hl, ht⟩ := List.forall_mem_cons.mp h
    rw [TmapMedian, List.length_cons]
    have := Tslow_median_bound xs
    nlinarith [ih ht]

/-- Size-only majorant from p. 44. Both ceilings use exact integer arithmetic. -/
def envelope (n : ℕ) : ℕ :=
  if n ≤ 20 then 463 else
    envelope ((n+4)/5) + envelope ((7*n+9)/10 + 3) + 17*n + 50
termination_by n
decreasing_by all_goals omega

theorem envelope_min (n : ℕ) : 463 ≤ envelope n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [envelope]
    split
    · exact le_rfl
    · have := ih ((n+4)/5) (by omega)
      omega

variable [Inhabited α]

/-- Correctness of the first recursive call identifies its pivot with `mom`. -/
theorem recursive_pivot (xs : List α) (h : 20 < xs.length) :
    mom_select (((xs.length+4)/5 - 1)/2) ((chop 5 xs).map slow_median) = mom xs := by
  rw [mom_select_eq (by rw [List.length_map, length_chop_five]; omega)]
  unfold mom median
  rw [List.length_map, length_chop_five]
  rfl

set_option wf.preprocess false in
/-- §3.4. The value used for the pivot is rewritten by `recursive_pivot`.
The terms following the map cost are partitioning, two lengths and a call. -/
def Tmom_select (k : ℕ) (xs : List α) : ℕ :=
  if h : xs.length ≤ 20 then Tslow_select k xs
  else
    let xss := chop 5 xs
    let ms := xss.map slow_median
    let ls := lower (mom xs) xs
    let es := equal (mom xs) xs
    let gs := upper (mom xs) xs
    Tmom_select (((xs.length + 4) / 5 - 1) / 2) ms +
    Tchop 5 xs.length + TmapMedian xss + (xs.length + 1) +
    (ls.length + 1) + (es.length + 1) + 1 +
    (if k < ls.length then Tmom_select k ls else if k < ls.length + es.length then 0
     else Tmom_select (k - ls.length - es.length) gs)
termination_by xs.length
decreasing_by
  all_goals
    have hh := mom_decreases (xs := xs) (by omega)
    first | exact hh.1 | exact hh.2.1 | exact hh.2.2

theorem time_envelope (n : ℕ) (k : ℕ) (xs : List α) (hn : xs.length ≤ n) :
    Tmom_select k xs ≤ envelope n := by
  induction n using Nat.strong_induction_on generalizing k xs with
  | h n ih =>
    rw [Tmom_select]
    split
    · next hs =>
        apply le_trans _ (envelope_min n)
        nlinarith [Tslow_bound k xs]
    · next hs =>
        rw [envelope, if_neg (by omega)]
        dsimp only
        have h₁ := ih ((n+4)/5) (by omega) (((xs.length+4)/5-1)/2)
          ((chop 5 xs).map slow_median) (by rw [List.length_map, length_chop_five]; omega)
        have h₂ := Tchop_bound 5 xs.length
        have h₃ := TmapMedian_bound (chop 5 xs) (fun _ h => (mem_chop h).2)
        rw [length_chop_five] at h₃
        have h₄ := partition_length (mom xs) xs
        obtain ⟨hl, hg⟩ := mom_bounds xs
        change (lower (mom xs) xs).length ≤ _ at hl
        change (upper (mom xs) xs).length ≤ _ at hg
        have step := ih ((7*n+9)/10+3) (by omega)
        split
        · have := step k (lower (mom xs) xs) (by omega)
          omega
        · split
          · omega
          · have := step (k - (lower (mom xs) xs).length - (equal (mom xs) xs).length)
              (upper (mom xs) xs) (by omega)
            omega

theorem Tmom_select_bound (k : ℕ) (xs : List α) : Tmom_select k xs ≤ envelope xs.length :=
  time_envelope _ _ _ le_rfl

end FunctionalAlgorithms.Selection

namespace FunctionalAlgorithms.Selection

/-! ## 3.5 Akra–Bazzi Light -/

/-- A finite initial segment is bounded, with no monotonicity assumption. -/
private theorem prefix_bound (f : ℕ → ℝ) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n ≤ N, f n ≤ B := by
  induction N with
  | zero =>
    exact ⟨max 0 (f 0), le_max_left _ _, fun n hn =>
      (Nat.eq_zero_of_le_zero hn).symm ▸ le_max_right _ _⟩
  | succ N ih =>
    obtain ⟨B,hB,h⟩ := ih
    refine ⟨max B (f (N+1)), hB.trans (le_max_left _ _), ?_⟩
    intro n hn
    by_cases he : n = N+1
    · subst n; exact le_max_right _ _
    · exact (h n (by omega)).trans (le_max_left _ _)

/-- The general induction only needs a fixed fractional saving after a
finite threshold. All additive overheads, including rounding, are allowed. -/
theorem linear_of_shrink (f : ℕ → ℝ) (l r : ℕ → ℕ) (N : ℕ) (δ A B : ℝ)
    (hd : 0 < δ) (ha : 0 ≤ A)
    (shrink : ∀ n > N, (l n : ℝ) + r n ≤ (1-δ)*n)
    (recurrence : ∀ n > N, f n ≤ f (l n) + f (r n) + A*n + B) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ n : ℕ, f n ≤ C*n + D := by
  obtain ⟨D,hD,hpre⟩ := prefix_bound f N
  let C := (A + |B| + D + 1) / δ
  have hc : 0 < C := by unfold C; positivity
  have hcd : C * δ = A + |B| + D + 1 := div_mul_cancel₀ _ hd.ne'
  refine ⟨C,D,hc,hD,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n ≤ N
    · exact (hpre n h).trans (le_add_of_nonneg_left (by positivity))
    have hg := shrink n (by omega)
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have hs : l n + r n < n := by
      have hh : (l n : ℝ) + r n < n := by nlinarith
      exact_mod_cast hh
    have hu := (recurrence n (by omega)).trans
      (add_le_add_right (add_le_add_right
        (add_le_add (ih (l n) (by omega)) (ih (r n) (by omega))) _) _)
    have hz := mul_le_mul_of_nonneg_left hg hc.le
    have hcost : B + D ≤ (|B| + D + 1) * n := by
      nlinarith [le_abs_self B, mul_nonneg (abs_nonneg B) (sub_nonneg.mpr h1)]
    linarith [congrArg (fun x : ℝ => x * n) hcd]

private theorem round_le (a b : ℝ) (ha : 0 < a) (n : ℕ) :
    (⌈a*n+b⌉₊ : ℝ) ≤ a*n+max b 0+1 := by
  have h : 0 ≤ a*n+max b 0 := by positivity
  exact le_trans (Nat.cast_le.mpr (Nat.ceil_le_ceil
    (add_le_add_left (le_max_left b 0) (a*n)))) (Nat.ceil_lt_add_one h).le

/-- Theorem 3.7. The offsets and the constant term may be negative.
The ceiling into natural numbers clips negative arguments to zero. -/
theorem akra_bazzi_light (f : ℕ → ℝ) (n₀ : ℕ) (a b c d A B : ℝ)
    (ha : 0 < a) (hc : 0 < c) (hs : a+c < 1) (hA : 0 ≤ A)
    (h : ∀ n > n₀, f n = f ⌈a*n+b⌉₊ + f ⌈c*n+d⌉₊ + A*n + B) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ n : ℕ, f n ≤ C*n + D := by
  let δ := (1-a-c)/2
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨m,hm⟩ := exists_nat_gt ((max b 0 + max d 0 + 2)/δ)
  apply linear_of_shrink f (fun n => ⌈a*n+b⌉₊) (fun n => ⌈c*n+d⌉₊)
    (max n₀ m) δ A B hd hA
  · intro n hn
    have hn' : (m : ℝ) < n := by exact_mod_cast (show m < n by omega)
    have hr := (div_lt_iff₀ hd).mp (hm.trans hn')
    dsimp only [δ] at hr ⊢
    linarith [round_le a b ha n, round_le c d hc n]
  · intro n hn; exact (h n (by omega)).le

/-- The rounded subproblems in the concrete recurrence shrink by at least
five percent together for n > 100. -/
theorem envelope_linear : ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ ∀ n : ℕ,
    (envelope n : ℝ) ≤ C*n + D := by
  apply linear_of_shrink (fun n => (envelope n : ℝ)) (fun n => (n+4)/5)
    (fun n => (7*n+9)/10+3) 100 (1/20) 17 50 (by norm_num) (by norm_num)
  · intro n hn
    have hi : 20 * ((n+4)/5 + ((7*n+9)/10+3)) ≤ 19*n := by omega
    have hr : (20:ℝ)*(((n+4)/5 : ℕ) + ((((7*n+9)/10+3 : ℕ) : ℝ))) ≤ 19*n := by
      exact_mod_cast hi
    linarith
  · intro n hn
    rw [envelope, if_neg (by omega)]
    push_cast
    exact le_rfl

/-- The same constants work for every rank and element type. -/
theorem Tmom_linear : ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧
    ∀ {α : Type*} [LinearOrder α] [Inhabited α] (k : ℕ) (xs : List α),
      (Tmom_select k xs : ℝ) ≤ C * xs.length + D := by
  obtain ⟨C,D,hC,hD,h⟩ := envelope_linear
  exact ⟨C,D,hC,hD,fun k xs =>
    (Nat.cast_le.mpr (Tmom_select_bound k xs)).trans (h xs.length)⟩

end FunctionalAlgorithms.Selection

namespace FunctionalAlgorithms.Selection

/-- Exercise 3.8, part 2. Multiply the sum of the two leading fractions
by `2*w`. The bound from `mom_bounds_general` contracts first at width 5. -/
theorem contracting_width (w : ℕ) : 2 + w + w / 2 < 2 * w ↔ 5 ≤ w := by omega

/-- Quantitative version including rounding. The first recursive call
processes all group medians and the second one processes at most one side. -/
theorem group_work_bound {α : Type*} [LinearOrder α] [Inhabited α]
    {w : ℕ} (hw : 0 < w) (xs : List α) :
    let ms := (chop w xs).map median
    let M := median ms
    2 * w * (ms.length + max (lower M xs).length (upper M xs).length) ≤
      (2 + w + w/2) * (xs.length + (w-1)) := by
  let g := (xs.length + (w-1)) / w
  let ms := (chop w xs).map median
  have he : ms.length = g := by rw [show ms = _ from rfl, List.length_map, length_chop hw]
  have hb : max (lower (median ms) xs).length (upper (median ms) xs).length ≤
      w/2 * g + (w-w/2)*(g/2) :=
    max_le (mom_bounds_general hw xs).1 (mom_bounds_general hw xs).2
  have hd : (w-w/2) * (g/2*2) ≤ (w-w/2) * g := Nat.mul_le_mul_left _ (by omega)
  have heq : w-w/2 + w/2 = w := by omega
  have hc : 2 * (ms.length + max (lower (median ms) xs).length
      (upper (median ms) xs).length) ≤ (2+w+w/2)*g := by
    rw [he]
    nlinarith [congrArg (fun z : ℕ => z*g) heq]
  calc
    _ = w * (2 * (ms.length + max (lower (median ms) xs).length
        (upper (median ms) xs).length)) := by dsimp only [ms]; ring
    _ ≤ w * ((2+w+w/2)*g) := Nat.mul_le_mul_left _ hc
    _ = (2+w+w/2)*(w*g) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

end FunctionalAlgorithms.Selection
