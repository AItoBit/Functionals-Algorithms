import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Algorithms, Verified! — Chapter 1, Basics

Lean 4 translation of the mathematical examples in the April 4, 2021 draft,
pp. 7–16. We use Lean's inductive types and Mathlib's mathematical numbers,
sets and multisets. The step counts below refer to the book's abstract
evaluation rules. They make no assumptions about a particular compiler.
-/

namespace FunctionalAlgorithms.Basics

variable {α β γ : Type*}

/-! ## 1.1–1.2.1  Total functions and pattern matching -/

/-- The usual two initial values complete the recurrence on p. 9. -/
def fib : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

theorem fib_step (n : ℕ) : fib (n + 2) = fib (n + 1) + fib n := by
  rw [fib]

/-- On lists too short for the displayed pattern, use the empty list. -/
def namedTail : List α → List α
  | _ :: (ys@(_ :: zs)) => ys ++ zs
  | _ => []

theorem namedTail_eq (x y : α) (zs : List α) :
    namedTail (x :: y :: zs) = (let ys := y :: zs; ys ++ zs) := rfl

theorem head_cases (xs : List α) :
    xs.head? = none ↔ xs = [] := by
  cases xs <;> simp

theorem pair_projections (x : α) (y : β) : (x, y).1 = x ∧ (x, y).2 = y := ⟨rfl, rfl⟩

theorem unit_unique (x : Unit) : x = () := rfl

/-! ## 1.2.2  Natural subtraction truncates before a cast -/

theorem cast_add (m n : ℕ) : ((m + n : ℕ) : ℝ) = (m : ℝ) + n := Nat.cast_add m n

theorem cast_sub_iff (m n : ℕ) : ((m - n : ℕ) : ℝ) = (m : ℝ) - n ↔ n ≤ m := by
  constructor
  · intro h
    have hn : (0 : ℝ) ≤ (m : ℝ) - n := h ▸ Nat.cast_nonneg (m - n)
    exact_mod_cast sub_nonneg.mp hn
  · exact Nat.cast_sub

theorem int_toNat (i : ℤ) :
    (i < 0 → i.toNat = 0) ∧ (0 ≤ i → (i.toNat : ℤ) = i) :=
  ⟨fun h => Int.toNat_of_nonpos h.le, Int.toNat_of_nonneg⟩

/-! ## 1.2.3  A multiset forgets order and retains multiplicities -/

abbrev mset (xs : List α) : Multiset α := ↑xs

def set_mset (s : Multiset α) : Set α := {a | a ∈ s}

theorem mset_eq_iff_perm (xs ys : List α) : mset xs = mset ys ↔ xs.Perm ys :=
  Multiset.coe_eq_coe

theorem mset_size (xs : List α) : (mset xs).card = xs.length := Multiset.coe_card xs

theorem mset_count [DecidableEq α] (a : α) (xs : List α) :
    (mset xs).count a = xs.count a := Multiset.coe_count a xs

theorem mset_append (xs ys : List α) : mset (xs ++ ys) = mset xs + mset ys := rfl

theorem set_mset_add (s t : Multiset α) :
    set_mset (s + t) = set_mset s ∪ set_mset t := by
  ext a
  exact Multiset.mem_add

theorem image_mset_spec (f : α → β) (s : Multiset α) (b : β) :
    b ∈ set_mset (s.map f) ↔ ∃ a ∈ s, f a = b := Multiset.mem_map

/-- Filtering preserves the element type, as required by the description on p. 10. -/
theorem filter_mset_spec (P : α → Prop) [DecidablePred P] (s : Multiset α) (a : α) :
    a ∈ set_mset (s.filter P) ↔ a ∈ set_mset s ∧ P a := Multiset.mem_filter

theorem sum_image_cons [AddCommMonoid β] (f : α → β) (x : α) (s : Multiset α) :
    ((x ::ₘ s).map f).sum = f x + (s.map f).sum := by simp

theorem sum_msets (xss : List (List α)) :
    ((mset xss).map mset).sum = mset xss.flatten := by
  induction xss with
  | nil => simp [mset]
  | cons xs xss ih =>
    change ((xs ::ₘ mset xss).map mset).sum = mset (xs ++ xss.flatten)
    rw [sum_image_cons, ih, mset_append]

/-! ## 1.3  Notation -/

theorem update_eq [DecidableEq α] (f : α → β) (a : α) (b : β) :
    Function.update f a b = fun x => if x = a then b else f x :=
  funext (Function.update_apply f a b)

theorem implication_iff (P Q R : Prop) : (P → Q → R) ↔ (P ∧ Q → R) :=
  ⟨fun f h => f h.1 h.2, fun f p q => f ⟨p, q⟩⟩

noncomputable def lg (x : ℝ) : ℝ := Real.logb 2 x

/-- At zero we use Mathlib's total logarithm, whose value there is zero. -/
theorem lg_le_iff (m n : ℕ) : lg m ≤ (n : ℝ) ↔ m ≤ 2 ^ n := by
  by_cases hm : m = 0
  · simp [hm, lg]
  have h : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  rw [lg, Real.logb_le_iff_le_rpow (by norm_num) h, Real.rpow_natCast]
  norm_cast

/-! ## 1.4  Structural and computation induction -/

def append : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: append xs ys

theorem append_assoc (xs ys zs : List α) :
    append (append xs ys) zs = append xs (append ys zs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [append, ih]

theorem append_eq (xs ys : List α) : append xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [append, ih, List.cons_append]

theorem length_append (xs ys : List α) :
    (append xs ys).length = xs.length + ys.length := by simp [append_eq]

/-- The relation contains precisely the recursive calls enabled at an input. -/
theorem computation_induction {calls : α → α → Prop} (termination : WellFounded calls)
    (P : α → Prop) (step : ∀ x, (∀ y, calls y x → P y) → P x) (x : α) : P x :=
  termination.induction x step

def gcd (m n : ℕ) : ℕ :=
  if n = 0 then m else gcd n (m % n)
termination_by n
decreasing_by exact Nat.mod_lt m (Nat.pos_of_ne_zero (by assumption))

theorem gcd_induction (P : ℕ → ℕ → Prop)
    (step : ∀ m n, (n ≠ 0 → P n (m % n)) → P m n) (m n : ℕ) : P m n := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    exact step m n (fun hn => ih (m % n) (Nat.mod_lt _ (Nat.pos_of_ne_zero hn)) n)

theorem gcd_eq_nat (m n : ℕ) : gcd m n = Nat.gcd m n := by
  refine gcd_induction (fun x y => gcd x y = Nat.gcd x y) ?_ m n
  intro x y ih
  rw [gcd]
  split
  · subst y
    simp
  · next hy =>
    rw [ih hy, Nat.gcd_comm x y, Nat.gcd_rec y x, Nat.gcd_comm y (x % y)]

/-! ## 1.5  Call-by-value accounting (1.1)

A measured result pairs a value with its abstract cost. The language-independent
rules below operate on measured subexpressions, mirroring the translation on
p. 13. Only the chosen branch is charged. A let-bound variable costs one step
each time it is read, while the defining expression is evaluated once.
-/

structure Measured (α : Type*) where
  value : α
  steps : ℕ

namespace Measured

def atom (x : α) : Measured α := ⟨x, 1⟩

def equation (body : Measured α) : Measured α := ⟨body.value, body.steps + 1⟩

def call (args : List ℕ) (callee : Measured α) : Measured α :=
  ⟨callee.value, args.sum + callee.steps⟩

def call₂ (f : α → β → Measured γ) (x : Measured α) (y : Measured β) : Measured γ :=
  call [x.steps, y.steps] (f x.value y.value)

def caseOf (e : Measured α) (branch : α → Measured β) : Measured β :=
  call [e.steps] (branch e.value)

def branchIf (test : Measured Bool) (yes no : Measured α) : Measured α :=
  caseOf test (fun b => if b then yes else no)

def letIn (e : Measured α) (body : Measured α → Measured β) : Measured β :=
  caseOf e (fun x => body (atom x))

theorem branchIf_steps (b : Measured Bool) (yes no : Measured α) :
    (branchIf b yes no).steps = b.steps + (if b.value then yes.steps else no.steps) := by
  cases h : b.value <;> simp [branchIf, caseOf, call, h]

theorem letIn_steps (e : Measured α) (body : Measured α → Measured β) :
    (letIn e body).steps = e.steps + (body (atom e.value)).steps := by
  simp [letIn, caseOf, call]

theorem let_twice (e : Measured ℕ) :
    (letIn e fun x => call₂ (fun a b => atom (a + b)) x x).steps = e.steps + 3 := by
  rw [letIn_steps]
  rfl

/-- Each constructor application is a primitive. Its two arguments are charged separately. -/
def cons (x : Measured α) (xs : Measured (List α)) : Measured (List α) :=
  call₂ (fun a as => atom (a :: as)) x xs

def appendEval : List α → List α → Measured (List α)
  | [], ys => equation (atom ys)
  | x :: xs, ys =>
      equation (cons (atom x) (call [(atom xs).steps, (atom ys).steps] (appendEval xs ys)))

theorem appendEval_rule (x : α) (xs ys : List α) :
    appendEval (x :: xs) ys =
      equation (cons (atom x) (call₂ appendEval (atom xs) (atom ys))) := rfl

theorem appendEval_value (xs ys : List α) : (appendEval xs ys).value = append xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem appendEval_nil (ys : List α) : (appendEval [] ys).steps = 2 := rfl

/-- The right-hand side costs four steps beyond the recursive call. The equation
rule on p. 13 adds one more for entering the definition. -/
theorem appendEval_cons (x : α) (xs ys : List α) :
    (appendEval (x :: xs) ys).steps = (appendEval xs ys).steps + 5 := by
  simp only [appendEval, equation, cons, atom, call₂, call, List.sum_cons, List.sum_nil]
  omega

end Measured

open Measured

/-- The noncanonical recurrence as printed on p. 14. -/
def TappendPrinted : List α → List α → ℕ
  | [], _ => 2
  | _ :: xs, ys => TappendPrinted xs ys + 4

/-- The canonical recurrence used in the rest of the chapter. -/
def Tappend : List α → List α → ℕ
  | [], _ => 1
  | _ :: xs, ys => Tappend xs ys + 1

theorem Tappend_eq (xs ys : List α) : Tappend xs ys = xs.length + 1 := by
  induction xs <;> simp [Tappend, *]

theorem TappendPrinted_eq (xs ys : List α) :
    TappendPrinted xs ys = 4 * xs.length + 2 := by
  induction xs <;> simp [TappendPrinted, *, Nat.mul_add]

theorem appendEval_steps (xs ys : List α) :
    (appendEval xs ys).steps = 5 * xs.length + 2 := by
  induction xs <;> simp [appendEval_nil, appendEval_cons, *, Nat.mul_add]

/-- The discrepancy between (1.1) and the displayed recurrence is one step per cons. -/
theorem append_cost_gap (xs ys : List α) :
    (appendEval xs ys).steps = TappendPrinted xs ys + xs.length := by
  rw [appendEval_steps, TappendPrinted_eq]
  omega

theorem append_cost_bounds (xs ys : List α) :
    Tappend xs ys ≤ TappendPrinted xs ys ∧
    TappendPrinted xs ys ≤ 4 * Tappend xs ys ∧
    Tappend xs ys ≤ (appendEval xs ys).steps ∧
    (appendEval xs ys).steps ≤ 5 * Tappend xs ys := by
  rw [Tappend_eq, TappendPrinted_eq, appendEval_steps]
  omega

/-! ## 1.5.1  Reversal with and without an accumulator -/

def rev : List α → List α
  | [] => []
  | x :: xs => append (rev xs) [x]

def itrev : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => itrev xs (x :: ys)

theorem rev_eq_reverse (xs : List α) : rev xs = xs.reverse := by
  induction xs <;> simp [rev, append_eq, *]

theorem length_rev (xs : List α) : (rev xs).length = xs.length := by
  simp [rev_eq_reverse]

theorem itrev_eq (xs ys : List α) : itrev xs ys = append (rev xs) ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => rw [itrev, ih, rev, append_assoc]; rfl

theorem rev_eq_itrev (xs : List α) : rev xs = itrev xs [] := by
  simp [itrev_eq, append_eq]

def Trev : List α → ℕ
  | [] => 1
  | x :: xs => Trev xs + Tappend (rev xs) [x] + 1

def Titrev : List α → List α → ℕ
  | [], _ => 1
  | x :: xs, ys => Titrev xs (x :: ys) + 1

theorem twice_Trev (xs : List α) :
    2 * Trev xs = (xs.length + 1) * (xs.length + 2) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Trev, Tappend_eq, length_rev, List.length_cons]
    linarith

/-- Exercise on p. 15. The preceding identity also proves the division is exact. -/
theorem Trev_exact (xs : List α) :
    Trev xs = (xs.length + 1) * (xs.length + 2) / 2 :=
  (Nat.div_eq_of_eq_mul_right (by decide) (twice_Trev xs).symm).symm

theorem Trev_upper (xs : List α) : Trev xs ≤ (xs.length + 1) ^ 2 := by
  nlinarith [twice_Trev xs]

theorem Titrev_eq (xs ys : List α) : Titrev xs ys = xs.length + 1 := by
  induction xs generalizing ys <;> simp [Titrev, *]

/-! ## 1.5.2–1.5.3  Uniform bounds in the step model

These pointwise estimates hold even at length zero. To apply them to another
cost measure, supply a uniform bound per abstract step. The chapter makes
no claim of a verified compiler or runtime.
-/

theorem absorb_constant (c t : ℕ) (ht : 0 < t) : t + c ≤ (1 + c) * t := by
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ht) _

theorem transfer_rev_bound (cost : List α → ℕ) (C : ℕ)
    (h : ∀ xs, cost xs ≤ C * Trev xs) (xs : List α) :
    cost xs ≤ C * (xs.length + 1) ^ 2 :=
  (h xs).trans (Nat.mul_le_mul_left C (Trev_upper xs))

theorem transfer_itrev_bound (cost : List α → List α → ℕ) (C : ℕ)
    (h : ∀ xs ys, cost xs ys ≤ C * Titrev xs ys) (xs ys : List α) :
    cost xs ys ≤ C * (xs.length + 1) := by
  simpa only [Titrev_eq] using h xs ys

end FunctionalAlgorithms.Basics
