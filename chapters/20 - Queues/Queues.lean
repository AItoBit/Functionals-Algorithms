import Basics

/-!
# Chapter 20. Queues

*Functional Algorithms, Verified!* (April 4, 2021, pp. 213–223 and Appendix B.6).
The first observer returns none on an empty queue. Both implementations
are proved correct against the same FIFO specification.
-/

namespace FunctionalAlgorithms.Queues

variable {α : Type*}

structure QueueSpec (α σ : Type*) where
  empty : σ
  enq : α → σ → σ
  deq : σ → σ
  first : σ → Option α
  isEmpty : σ → Bool
  list : σ → List α
  invar : σ → Prop
  list_empty : list empty = []
  list_enq : ∀ {q}, invar q → ∀ x, list (enq x q) = list q ++ [x]
  list_deq : ∀ {q}, invar q → list (deq q) = (list q).tail
  first_spec : ∀ {q}, invar q → first q = (list q).head?
  empty_spec : ∀ {q}, invar q → (isEmpty q = true ↔ list q = [])
  inv_empty : invar empty
  inv_enq : ∀ {q}, invar q → ∀ x, invar (enq x q)
  inv_deq : ∀ {q}, invar q → invar (deq q)

/-! ## 20.2 Pairs of lists -/

namespace Pair
open FunctionalAlgorithms.Basics (itrev itrev_eq rev_eq_reverse append_eq Titrev Titrev_eq)

abbrev Q (α : Type*) := List α × List α
def empty : Q α := ([], [])
def list (q : Q α) := q.1 ++ q.2.reverse
def invar (q : Q α) := q.1 = [] → q.2 = []

def norm : Q α → Q α
  | ([], rs) => (itrev rs [], [])
  | (x :: xs, rs) => (x :: xs, rs)

def enq (x : α) (q : Q α) : Q α := norm (q.1, x :: q.2)
def deq : Q α → Q α
  | ([], rs) => ([], rs)
  | (_ :: fs, rs) => norm (fs, rs)

def first (q : Q α) := q.1.head?
def isEmpty (q : Q α) := q.1.isEmpty

theorem norm_list (q : Q α) : list (norm q) = list q := by
  obtain ⟨f, r⟩ := q
  cases f <;> simp [norm, list, itrev_eq, rev_eq_reverse, append_eq]

theorem norm_inv (q : Q α) : invar (norm q) := by
  obtain ⟨f, r⟩ := q
  cases f <;> simp [norm, invar]

theorem list_enq (x : α) (q : Q α) : list (enq x q) = list q ++ [x] := by
  rw [enq, norm_list]
  simp [list]

theorem list_deq {q : Q α} (h : invar q) : list (deq q) = (list q).tail := by
  obtain ⟨f, r⟩ := q
  cases f with
  | nil => rw [show r = [] from h rfl]; rfl
  | cons x fs => rw [deq, norm_list]; rfl

theorem first_spec {q : Q α} (h : invar q) : first q = (list q).head? := by
  obtain ⟨f, r⟩ := q
  cases f with
  | nil => rw [show r = [] from h rfl]; rfl
  | cons => rfl

theorem empty_spec {q : Q α} (h : invar q) : isEmpty q = true ↔ list q = [] := by
  simp only [isEmpty, list, List.isEmpty_iff, List.append_eq_nil_iff, List.reverse_eq_nil_iff]
  exact ⟨fun h₀ => ⟨h₀, h h₀⟩, And.left⟩

theorem inv_deq {q : Q α} (h : invar q) : invar (deq q) := by
  obtain ⟨f, r⟩ := q
  cases f with
  | nil => exact h
  | cons => exact norm_inv _

def implementation : QueueSpec α (Q α) where
  empty := empty
  enq := enq
  deq := deq
  first := first
  isEmpty := isEmpty
  list := list
  invar := invar
  list_empty := rfl
  list_enq := fun _ x => list_enq x _
  list_deq := list_deq
  first_spec := first_spec
  empty_spec := empty_spec
  inv_empty := fun _ => rfl
  inv_enq := fun _ _ => norm_inv _
  inv_deq := inv_deq

/-! Appendix B.6. We move the old potential to the right of each inequality
to avoid truncated natural subtraction. -/

def potential (q : Q α) := q.2.length

def Tnorm : Q α → ℕ
  | ([], rs) => Titrev rs [] + 1
  | (_ :: _, _) => 1

def Tenq (x : α) (q : Q α) := Tnorm (q.1, x :: q.2) + 1
def Tdeq : Q α → ℕ
  | ([], _) => 1
  | (_ :: fs, rs) => Tnorm (fs, rs) + 1

def Tfirst (_ : Q α) := 1
def TisEmpty (_ : Q α) := 1

theorem norm_bound (q : Q α) : Tnorm q + potential (norm q) ≤ potential q + 2 := by
  obtain ⟨f, r⟩ := q
  cases f <;> simp [Tnorm, potential, norm, Titrev_eq]
  omega

theorem enq_bound (x : α) (q : Q α) : Tenq x q + potential (enq x q) ≤ potential q + 4 := by
  have h := norm_bound (q.1, x :: q.2)
  change _ ≤ q.2.length + 1 + 2 at h
  rw [Tenq, enq]
  change _ ≤ q.2.length + 4
  omega

theorem deq_bound (q : Q α) : Tdeq q + potential (deq q) ≤ potential q + 3 := by
  obtain ⟨f, r⟩ := q
  cases f with
  | nil => rw [Tdeq, deq]; omega
  | cons x xs =>
    have h := norm_bound (xs, r)
    rw [Tdeq, deq]
    change _ ≤ potential (xs, r) + 3
    omega

end Pair

/-! ## 20.3 Stepped reversal and the Hood–Melville queue -/

def rev_step : List α × List α → List α × List α
  | ([], ys) => ([], ys)
  | (x :: xs, ys) => (xs, x :: ys)

/-- Lemma 20.1. -/
theorem rev_step_iter (xs ys : List α) :
    rev_step^[xs.length] (xs, ys) = ([], xs.reverse ++ ys) := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, Function.iterate_succ_apply, rev_step, ih]
    simp

theorem three_phases (f r : List α) :
    let r' := (rev_step^[r.length] (r, [])).2
    let f' := (rev_step^[f.length] (f, [])).2
    (rev_step^[f'.length] (f', r')).2 = f ++ r.reverse := by
  dsimp only
  rw [rev_step_iter, rev_step_iter, rev_step_iter]
  simp

namespace RealTime

inductive Status (α : Type*) where
  | idle
  | rev (ok : ℕ) (f f' r r' : List α)
  | app (ok : ℕ) (f' r' : List α)
  | done (fr : List α)
  deriving Repr

open Status

structure Q (α : Type*) where
  lenf : ℕ
  front : List α
  status : Status α
  rear : List α
  lenr : ℕ
  deriving Repr

def exec : Status α → Status α
  | rev n (x :: f) f' (y :: r) r' => rev (n+1) f (x :: f') r (y :: r')
  | rev n [] f' [y] r' => app n f' (y :: r')
  | app 0 _ r' => done r'
  | app (n+1) (x :: f') r' => app n f' (x :: r')
  | s => s

def invalidate : Status α → Status α
  | rev n f f' r r' => rev (n-1) f f' r r'
  | app 0 _ (_ :: r') => done r'
  | app n f' r' => app (n-1) f' r'
  | s => s

def settle (q : Q α) : Status α → Q α
  | done fr => {q with status := idle, front := fr}
  | s => {q with status := s}

def exec2 (q : Q α) := settle q (exec (exec q.status))

def start (q : Q α) : Q α :=
  {q with lenf := q.lenf + q.lenr, status := rev 0 q.front [] q.rear [], rear := [], lenr := 0}

def check (q : Q α) := if q.lenr ≤ q.lenf then exec2 q else exec2 (start q)

def empty : Q α := ⟨0, [], idle, [], 0⟩
def first (q : Q α) := q.front.head?
def isEmpty (q : Q α) := q.front.isEmpty

def addRear (x : α) (q : Q α) := {q with rear := x :: q.rear, lenr := q.lenr + 1}
def dropFront (q : Q α) := {q with lenf := q.lenf - 1, front := q.front.tail, status := invalidate q.status}

def enq (x : α) (q : Q α) := check (addRear x q)
def deq (q : Q α) := check (dropFront q)

def inv_st : Status α → Prop
  | rev n f f' r r' => f.length + 1 = r.length ∧ f'.length = r'.length ∧ n ≤ f'.length
  | app n f' r' => n ≤ f'.length ∧ f'.length < r'.length
  | _ => True

/-- The value being built, expressed without running any further transitions. -/
def target (front : List α) : Status α → List α
  | idle => front
  | rev n f f' r r' => (f'.take n).reverse ++ f ++ r.reverse ++ r'
  | app n f' r' => (f'.take n).reverse ++ r'
  | done fr => fr

def rem_steps : Status α → ℕ
  | rev n f _ _ _ => 2 * f.length + n + 2
  | app n _ _ => n + 1
  | _ => 0

def front_list (q : Q α) := target q.front q.status
def rear_list (q : Q α) := q.rear.reverse
def list (q : Q α) := front_list q ++ rear_list q

/-- Scheduling invariant with a temporary allowance for unperformed steps.
At zero allowance these are the two inequalities and the nonzero counter
condition of p. 222. -/
def budget (front rear slack : ℕ) : Status α → Prop
  | rev n f f' _ _ =>
    2 * rear ≤ f'.length + slack ∧ (slack = 0 → n ≠ 0) ∧
    2 * f.length + n + 2 ≤ 2 * front + slack
  | app n _ r' => 2 * rear ≤ r'.length + slack ∧ n + 1 ≤ 2 * front + slack
  | _ => True

structure invar (q : Q α) : Prop where
  lenF : q.lenf = (front_list q).length
  lenR : q.lenr = q.rear.length
  balance : q.lenr ≤ q.lenf
  time : budget q.front.length q.lenr 0 q.status
  extendsFront : ∃ rest, front_list q = q.front ++ rest
  notDone : ∀ xs, q.status ≠ done xs
  state : inv_st q.status

variable {s : Status α} {q : Q α} {m n d : ℕ}

theorem exec_valid (h : inv_st s) : inv_st (exec s) := by
  fun_cases exec s <;> simp_all [inv_st] <;> omega

theorem exec_target (f : List α) (h : inv_st s) : target f (exec s) = target f s := by
  fun_cases exec s <;> simp_all [target, inv_st]

theorem exec_budget (h : inv_st s) (hb : budget m n (d+1) s) :
    budget m n d (exec s) := by
  fun_cases exec s <;> simp_all [budget, inv_st] <;> try omega
  cases s with
  | rev n f u r v =>
    cases f with
    | nil =>
      have hr : r.length = 1 := h.1.symm
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hr
      simp_all
      rename_i contra
      exact (contra _ _ _ _ rfl rfl rfl rfl).elim
    | cons x f =>
      cases r <;> simp_all
      rename_i contra
      exact (contra _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl).elim
  | app n u v =>
    cases n <;> cases u <;> simp_all
    rename_i contra
    exact (contra _ _ _ _ rfl rfl rfl rfl).elim
  | _ => trivial

theorem exec_remaining (h : inv_st s) :
    rem_steps (exec s) = rem_steps s - 1 := by
  fun_cases exec s <;> simp_all [rem_steps, inv_st] <;> try omega
  cases s with
  | rev n f u r v =>
    cases f with
    | nil =>
      have hr : r.length = 1 := h.1.symm
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hr
      simp_all
      rename_i contra
      exact (contra _ _ _ _ rfl rfl rfl rfl).elim
    | cons x f =>
      cases r <;> simp_all
      rename_i contra
      exact (contra _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl).elim
  | app n u v =>
    cases n <;> cases u <;> simp_all
    rename_i contra
    exact (contra _ _ _ _ rfl rfl rfl rfl).elim
  | _ => trivial

theorem exec_active (h : s ≠ idle) : exec s ≠ idle := by
  fun_cases exec s <;> simp_all

/-- The closed-form abstraction agrees with evaluation until completion.
An idle queue already uses its front directly. -/
theorem finishes (front : List α) (h : inv_st s) (ha : s ≠ idle) :
    exec^[rem_steps s] s = done (target front s) := by
  suffices ∀ k (t : Status α), inv_st t → t ≠ idle → rem_steps t = k →
      exec^[k] t = done (target front t) from this _ _ h ha rfl
  intro k
  induction k with
  | zero =>
    intro t ht hn he
    cases t <;> simp_all [rem_steps, target]
  | succ k ih =>
    intro t ht hn he
    rw [Function.iterate_succ_apply, ih _ (exec_valid ht) (exec_active hn)
      (by rw [exec_remaining ht, he]; omega), exec_target front ht]

theorem budget_addRear (h : budget m n 0 s) : budget m (n+1) 2 s := by
  cases s <;> simp [budget] at * <;> omega

theorem invalidate_valid (h : inv_st s) : inv_st (invalidate s) := by
  fun_cases invalidate s <;> simp_all [inv_st] <;> omega

theorem budget_dropFront (h : budget m n 0 s) :
    budget (m-1) n 2 (invalidate s) := by
  fun_cases invalidate s <;> simp_all [budget] <;> try omega

theorem invalidate_target (front : List α) (h : inv_st s) (hb : budget m n 0 s)
    (hd : ∀ xs, s ≠ done xs) :
    target front.tail (invalidate s) = (target front s).tail := by
  cases s with
  | idle => rfl
  | done fr => exact (hd fr rfl).elim
  | rev k f u r v =>
    cases k with
    | zero => simp [budget] at hb
    | succ k =>
      have hk : k < u.length := h.2.2
      simp only [invalidate, target, Nat.add_sub_cancel]
      conv_rhs => rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
      rfl
  | app k u v =>
    cases k with
    | zero =>
      cases v with
      | nil => simp [inv_st] at h
      | cons => rfl
    | succ k =>
      have hk : k < u.length := h.1
      simp only [invalidate, target, Nat.add_sub_cancel]
      conv_rhs => rw [List.take_succ_eq_append_getElem hk, List.reverse_append]
      rfl

/-- At the boundary between two operations, a non-idle reversal leaves
at least one slot of length margin for the next update. -/
theorem active_margin (h : invar q) (ha : q.status ≠ idle) : q.lenr < q.lenf := by
  obtain ⟨hf, _, _, hb, _, hd, hs⟩ := h
  unfold front_list at hf
  cases he : q.status with
  | idle => exact (ha he).elim
  | done fr => exact (hd fr he).elim
  | rev | app =>
    rw [he] at hf hb hs
    simp only [target, List.length_append, List.length_reverse, List.length_take,
      budget, inv_st] at hf hb hs
    omega

theorem idle_of_nil_front (h : invar q) (he : q.front = []) : q.status = idle := by
  have hb := h.time
  have hd := h.notDone
  rw [he, List.length_nil] at hb
  cases hs : q.status with
  | idle => rfl
  | done fr => exact (hd fr hs).elim
  | rev | app => rw [hs] at hb; simp [budget] at hb

theorem empty_of_nil_front (h : invar q) (he : q.front = []) :
    front_list q = [] ∧ q.rear = [] := by
  have hf : front_list q = [] := by
    rw [front_list, idle_of_nil_front h he, target, he]
  have h₀ := h.balance
  rw [h.lenR, h.lenF, hf] at h₀
  exact ⟨hf, List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h₀)⟩

/-- Intermediate invariant just before the two scheduled steps. -/
structure Pending (q : Q α) : Prop where
  lenF : q.lenf = (front_list q).length
  lenR : q.lenr = q.rear.length
  balance : q.lenr ≤ q.lenf + 1
  time : budget q.front.length q.lenr 2 q.status
  extendsFront : ∃ rest, front_list q = q.front ++ rest
  state : inv_st q.status
  trigger : q.lenf < q.lenr → q.status = idle

theorem add_pending (h : invar q) (x : α) : Pending (addRear x q) := by
  refine ⟨h.lenF, ?_, Nat.succ_le_succ h.balance, budget_addRear h.time,
    h.extendsFront, h.state, ?_⟩
  · simp [addRear, h.lenR]
  · change q.lenf < q.lenr + 1 → q.status = idle
    intro he
    by_contra hn
    have := active_margin h hn
    omega

theorem drop_front_list (h : invar q) :
    front_list (dropFront q) = (front_list q).tail :=
  invalidate_target q.front h.state h.time h.notDone

theorem drop_pending (h : invar q) : Pending (dropFront q) := by
  refine ⟨?_, h.lenR, ?_, ?_, ?_, invalidate_valid h.state, ?_⟩
  · rw [drop_front_list h, List.length_tail, ← h.lenF]; rfl
  · change q.lenr ≤ q.lenf - 1 + 1
    have := h.balance
    omega
  · change budget q.front.tail.length q.lenr 2 (invalidate q.status)
    rw [List.length_tail]
    exact budget_dropFront h.time
  · rw [drop_front_list h]
    by_cases he : q.front = []
    · exact ⟨[], by simp [dropFront, he, (empty_of_nil_front h he).1]⟩
    · obtain ⟨xs, hx⟩ := h.extendsFront
      exact ⟨xs, by rw [hx, List.tail_append_of_ne_nil he]; rfl⟩
  · change q.lenf - 1 < q.lenr → invalidate q.status = idle
    intro he
    by_cases hs : q.status = idle
    · rw [hs]; rfl
    · have := active_margin h hs
      omega

theorem settle_spec (h : Pending q) (hb : q.lenr ≤ q.lenf)
    (hs : inv_st s) (ht : budget q.front.length q.lenr 0 s)
    (he : target q.front s = front_list q) :
    invar (settle q s) ∧ list (settle q s) = list q := by
  have hf := h.lenF.trans (congrArg List.length he.symm)
  obtain ⟨rest, hr⟩ := h.extendsFront
  have hp := he.trans hr
  cases s with
  | done fr =>
    change fr = front_list q at he
    refine ⟨⟨hf, h.lenR, hb, trivial, ⟨[], (List.append_nil fr).symm⟩,
      by simp [settle], trivial⟩, ?_⟩
    change fr ++ rear_list q = front_list q ++ rear_list q
    rw [he]
  | idle | rev | app =>
    refine ⟨⟨hf, h.lenR, hb, ht, ⟨rest, hp⟩, by simp [settle], hs⟩, ?_⟩
    exact congrArg (· ++ rear_list q) he

theorem exec2_spec (h : Pending q) (hb : q.lenr ≤ q.lenf) :
    invar (exec2 q) ∧ list (exec2 q) = list q := by
  have h₁ := exec_valid h.state
  have t₁ := exec_budget (d := 1) h.state h.time
  exact settle_spec h hb (exec_valid h₁) (exec_budget (d := 0) h₁ t₁)
    ((exec_target q.front h₁).trans (exec_target q.front h.state))

theorem start_spec (h : Pending q) (hb : q.lenf < q.lenr) :
    Pending (start q) ∧ list (start q) = list q := by
  have hf : front_list q = q.front := by rw [front_list, h.trigger hb, target]
  have hlen : q.lenf = q.front.length := h.lenF.trans (congrArg List.length hf)
  have he : q.front.length + 1 = q.rear.length := by
    have := h.lenR
    have := h.balance
    omega
  have hv : front_list (start q) = q.front ++ q.rear.reverse := by
    simp [front_list, target, start]
  refine ⟨⟨?_, rfl, Nat.zero_le _, ?_, ⟨q.rear.reverse, hv⟩, ⟨he, rfl, le_rfl⟩, ?_⟩, ?_⟩
  · rw [hv]
    simp [start, hlen, h.lenR]
  · simp [start, budget]
  · simp [start]
  · rw [list, hv, list, hf]
    simp [rear_list, start]

theorem check_spec (h : Pending q) : invar (check q) ∧ list (check q) = list q := by
  unfold check
  split
  · exact exec2_spec h (by assumption)
  · rename_i hn
    obtain ⟨hs, he⟩ := start_spec h (lt_of_not_ge hn)
    obtain ⟨hi, hl⟩ := exec2_spec hs (Nat.zero_le _)
    exact ⟨hi, hl.trans he⟩

theorem inv_empty : invar (empty : Q α) :=
  ⟨rfl, rfl, le_rfl, trivial, ⟨[], rfl⟩, by simp [empty], trivial⟩

theorem inv_enq (h : invar q) (x : α) : invar (enq x q) :=
  (check_spec (add_pending h x)).1

theorem inv_deq (h : invar q) : invar (deq q) := (check_spec (drop_pending h)).1

theorem list_enq (h : invar q) (x : α) : list (enq x q) = list q ++ [x] := by
  rw [enq, (check_spec (add_pending h x)).2]
  simp [list, addRear, front_list, rear_list]

theorem list_deq (h : invar q) : list (deq q) = (list q).tail := by
  rw [deq, (check_spec (drop_pending h)).2, list, list, drop_front_list h]
  by_cases hf : q.front = []
  · obtain ⟨he, hr⟩ := empty_of_nil_front h hf
    simp [he, rear_list, dropFront, hr]
  · obtain ⟨xs, he⟩ := h.extendsFront
    have hn : front_list q ≠ [] := by simp [he, hf]
    rw [List.tail_append_of_ne_nil hn]
    rfl

theorem first_spec (h : invar q) : first q = (list q).head? := by
  by_cases hf : q.front = []
  · obtain ⟨he, hr⟩ := empty_of_nil_front h hf
    simp [first, list, rear_list, he, hr, hf]
  · obtain ⟨xs, he⟩ := h.extendsFront
    rw [first, list, he]
    cases hs : q.front with
    | nil => contradiction
    | cons => rfl

theorem empty_spec (h : invar q) : isEmpty q = true ↔ list q = [] := by
  rw [isEmpty, List.isEmpty_iff, list]
  constructor
  · intro hf
    obtain ⟨he, hr⟩ := empty_of_nil_front h hf
    simp [he, rear_list, hr]
  · intro he
    obtain ⟨xs, hx⟩ := h.extendsFront
    rw [hx] at he
    exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp he).1).1

def implementation : QueueSpec α (Q α) where
  empty := empty
  enq := enq
  deq := deq
  first := first
  isEmpty := isEmpty
  list := list
  invar := invar
  list_empty := rfl
  list_enq := list_enq
  list_deq := list_deq
  first_spec := first_spec
  empty_spec := empty_spec
  inv_empty := inv_empty
  inv_enq := inv_enq
  inv_deq := inv_deq

end RealTime
end FunctionalAlgorithms.Queues
