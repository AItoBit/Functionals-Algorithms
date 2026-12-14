import Knuth
import BinaryTrees
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Range
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Dynamic programming

Chapter 18 of *Functional Algorithms, Verified!* (April 4, 2021 draft, pp. 189–208).
The development uses explicit state transformers to expose exactly which memory
is read and written. Missing graph edges are represented by positive infinity.
-/

namespace FunctionalAlgorithms.DynamicProgramming

section General
variable {K V S A B C D : Type}

/-! ## 18.1–18.2 State, memoization and the logical relation -/

abbrev Mem (K V : Type) := K → Option V
abbrev Prog (S A : Type) := S → A × S

def empty : Mem K V := fun _ => none
def ret (a : A) : Prog S A := fun s => (a, s)
def bindS (p : Prog S A) (f : A → Prog S B) : Prog S B := fun s => let v := p s; f v.1 v.2
def getS : Prog S S := fun s => (s,s)
def setS (s : S) : Prog S Unit := fun _ => ((),s)

def appS (f : Prog S (A → Prog S B)) (x : Prog S A) : Prog S B :=
  bindS f (fun g => bindS x g)

def store [DecidableEq K] (m : Mem K V) (k : K) (v : V) : Mem K V :=
  fun i => if i = k then some v else m i

def cmem (f : K → V) (m : Mem K V) : Prop := ∀ k v, m k = some v → f k = v

def Rel (f : K → V) (R : A → B → Prop) (x : A) (p : Prog (Mem K V) B) : Prop :=
  ∀ m, cmem f m → R x (p m).1 ∧ cmem f (p m).2

def Arrow (R : A → B → Prop) (Q : C → D → Prop) (f : A → C) (g : B → D) : Prop :=
  ∀ x y, R x y → Q (f x) (g y)

variable {f : K → V} {R : A → B → Prop} {Q : C → D → Prop}

theorem cmem_empty (f : K → V) : cmem f empty := by simp [cmem, empty]

theorem cmem_store [DecidableEq K] {m : Mem K V} (h : cmem f m) (k : K) :
    cmem f (store m k (f k)) := by
  intro i v hv
  unfold store at hv
  split at hv
  · next hi => subst i; exact Option.some.inj hv
  · exact h _ _ hv

theorem rel_ret {x : A} {y : B} (h : R x y) : Rel f R x (ret y) :=
  fun _ hm => ⟨h, hm⟩

theorem rel_bind {x : A} {p : Prog (Mem K V) B} {z : C} {g : B → Prog (Mem K V) D}
    (h : Rel f R x p) (hg : ∀ y, R x y → Rel f Q z (g y)) :
    Rel f Q z (bindS p g) := by
  intro m hm
  obtain ⟨hr, hm'⟩ := h m hm
  exact hg _ hr _ hm'

theorem rel_app {x : A} {p : Prog (Mem K V) B} {g : A → C}
    {q : Prog (Mem K V) (B → Prog (Mem K V) D)}
    (hx : Rel f R x p) (hg : Rel f (Arrow R (Rel f Q)) g q) :
    Rel f Q (g x) (appS q p) :=
  rel_bind hg (fun _ h => rel_bind hx (fun y hy => h x y hy))

theorem rel_empty {a : A} {p : Prog (Mem K V) A} (h : Rel f Eq a p) :
    (p empty).1 = a := (h empty (cmem_empty f)).1.symm

def recall (k : K) (p : Prog (Mem K V) V) : Prog (Mem K V) V := fun m =>
  match m k with
  | none => p m
  | some v => (v,m)

def commit [DecidableEq K] (k : K) (p : Prog (Mem K V) V) : Prog (Mem K V) V :=
  bindS p (fun v m => (v, store m k v))

/-- The state written on a miss includes entries learned by the recursive call. -/
def memo [DecidableEq K] (k : K) (p : Prog (Mem K V) V) : Prog (Mem K V) V :=
  recall k (commit k p)

/-- The printed memo₁ writes into the snapshot from before the recursive call.
Both versions preserve consistency. Only memo retains all the new entries. -/
def memo1 [DecidableEq K] (k : K) (p : Prog (Mem K V) V) : Prog (Mem K V) V :=
  bindS getS fun m =>
    match m k with
    | none => bindS p (fun a => bindS (setS (store m k a)) (fun _ => ret a))
    | some a => ret a

theorem rel_recall {k : K} {p : Prog (Mem K V) V} (h : Rel f Eq (f k) p) :
    Rel f Eq (f k) (recall k p) := by
  intro m hm
  unfold recall
  cases e : m k with
  | none => exact h m hm
  | some v => exact ⟨hm k v e, hm⟩

theorem rel_commit [DecidableEq K] {k : K} {p : Prog (Mem K V) V}
    (h : Rel f Eq (f k) p) : Rel f Eq (f k) (commit k p) := by
  intro m hm
  obtain ⟨hv, hm'⟩ := h m hm
  refine ⟨hv, ?_⟩
  change cmem f (store (p m).2 k (p m).1)
  rw [← hv]
  exact cmem_store hm' _

theorem rel_memo [DecidableEq K] {k : K} {p : Prog (Mem K V) V}
    (h : Rel f Eq (f k) p) : Rel f Eq (f k) (memo k p) := rel_recall (rel_commit h)

theorem rel_memo1 [DecidableEq K] {k : K} {p : Prog (Mem K V) V}
    (h : Rel f Eq (f k) p) : Rel f Eq (f k) (memo1 k p) := by
  intro m hm
  simp only [memo1, bindS, getS]
  cases e : m k with
  | none =>
    have hv := (h m hm).1
    refine ⟨hv, ?_⟩
    change cmem f (store m k (p m).1)
    rw [← hv]
    exact cmem_store hm _
  | some v => exact ⟨hm k v e, hm⟩

abbrev FibProg := Prog (Mem ℕ ℕ) ℕ

def addS (u v : FibProg) : FibProg := bindS u fun a => bindS v fun b => ret (a+b)

def fib1 : ℕ → FibProg
  | 0 => commit 0 (ret 0)
  | 1 => commit 1 (ret 1)
  | n+2 => commit (n+2) (addS (recall n (fib1 n)) (recall (n+1) (fib1 (n+1))))

def fib2 : ℕ → FibProg
  | 0 => memo 0 (ret 0)
  | 1 => memo 1 (ret 1)
  | n+2 => memo (n+2) (addS (fib2 n) (fib2 (n+1)))

def fib3 : ℕ → FibProg
  | 0 => ret 0
  | 1 => ret 1
  | n+2 => memo1 (n+2) (addS (fib3 n) (fib3 (n+1)))

def fib4 : ℕ → FibProg
  | 0 => ret 0
  | 1 => ret 1
  | n+2 => memo1 (n+2) (appS (appS (ret (fun a => ret (fun b => ret (a+b))))
      (fib4 n)) (fib4 (n+1)))

theorem rel_add {x y : ℕ} {u v : FibProg} (hu : Rel Nat.fib Eq x u)
    (hv : Rel Nat.fib Eq y v) : Rel Nat.fib Eq (x+y) (addS u v) :=
  rel_bind hu (fun _ hx => rel_bind hv (fun _ hy => rel_ret (congrArg₂ Nat.add hx hy)))

theorem fib1_correct (n : ℕ) : Rel Nat.fib Eq (Nat.fib n) (fib1 n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact rel_commit (rel_ret rfl)
  | one => exact rel_commit (rel_ret rfl)
  | more n h j =>
    rw [fib1]
    apply rel_commit
    rw [Nat.fib_add_two]
    exact rel_add (rel_recall h) (rel_recall j)

theorem fib2_correct (n : ℕ) : Rel Nat.fib Eq (Nat.fib n) (fib2 n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact rel_memo (rel_ret rfl)
  | one => exact rel_memo (rel_ret rfl)
  | more n h j =>
    rw [fib2]
    apply rel_memo
    rw [Nat.fib_add_two]
    exact rel_add h j

theorem fib3_correct (n : ℕ) : Rel Nat.fib Eq (Nat.fib n) (fib3 n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact rel_ret rfl
  | one => exact rel_ret rfl
  | more n h j =>
    rw [fib3]
    apply rel_memo1
    rw [Nat.fib_add_two]
    exact rel_add h j

theorem fib4_correct (n : ℕ) : Rel Nat.fib Eq (Nat.fib n) (fib4 n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact rel_ret rfl
  | one => exact rel_ret rfl
  | more n h j =>
    rw [fib4]
    apply rel_memo1
    rw [Nat.fib_add_two]
    refine rel_app (g := Nat.add (Nat.fib n)) j (rel_app (g := Nat.add) h (rel_ret ?_))
    intro a b hab
    apply rel_ret
    intro c d hcd
    exact rel_ret (congrArg₂ Nat.add hab hcd)

theorem fib4_empty (n : ℕ) : (fib4 n empty).1 = Nat.fib n := rel_empty (fib4_correct n)

/-- The two registers of the introductory iterative program. -/
def registers : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | n+1 => let p := registers n; (p.2, p.1+p.2)

theorem registers_eq (n : ℕ) : registers n = (Nat.fib n, Nat.fib (n+1)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [registers, ih, Nat.fib_add_two]

/-! ## 18.3 Monadic lifting of branches and higher-order functions -/

def ifS (cond : Prog S Bool) (x y : Prog S A) : Prog S A :=
  bindS cond fun b => if b then x else y

theorem rel_if {b : Bool} {test : Prog (Mem K V) Bool} {x y : A}
    {p q : Prog (Mem K V) B} (hb : Rel f Eq b test)
    (hx : b = true → Rel f R x p) (hy : b ≠ true → Rel f R y q) :
    Rel f R (if b then x else y) (ifS test p q) := by
  apply rel_bind hb
  intro b' h
  subst b'
  split <;> first | apply hx; assumption | apply hy; assumption

def mapS (g : A → Prog S B) : List A → Prog S (List B)
  | [] => ret []
  | x :: xs => bindS (g x) fun a => bindS (mapS g xs) fun ys => ret (a :: ys)

def liftedMap : Prog S ((A → Prog S B) → Prog S (List A → Prog S (List B))) :=
  ret fun g => ret (mapS g)

theorem rel_map {g : A → C} {p : A → Prog (Mem K V) D} (xs : List A)
    (h : ∀ a ∈ xs, Rel f Q (g a) (p a)) :
    Rel f (List.Forall₂ Q) (xs.map g) (mapS p xs) := by
  induction xs with
  | nil => exact rel_ret .nil
  | cons x xs ih =>
    rw [List.map_cons, mapS]
    refine rel_bind (h x (by simp)) fun a ha => ?_
    exact rel_bind (ih fun y hy => h y (by simp [hy])) fun ys hys => rel_ret (.cons ha hys)

theorem rel_map_eq {g : A → C} {p : A → Prog (Mem K V) C} (xs : List A)
    (h : ∀ a ∈ xs, Rel f Eq (g a) (p a)) :
    Rel f Eq (xs.map g) (mapS p xs) := by
  simpa only [List.forall₂_eq_eq_eq] using rel_map xs h

theorem rel_liftedMap {g : A → C} {p : A → Prog (Mem K V) D} (xs : List A)
    (h : ∀ a ∈ xs, Rel f Q (g a) (p a)) :
    Rel f (List.Forall₂ Q) (xs.map g)
      (appS (appS liftedMap (ret p)) (ret xs)) := rel_map xs h

theorem fib_sum (n : ℕ) : Nat.fib (n+1) = 1 + ((List.range n).map Nat.fib).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.fib_add_two, ih, List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_singleton, List.sum_singleton]
    omega

/-- Fuel is a structural termination witness. Every recursive input is smaller. -/
def fibSumAux : ℕ → ℕ → FibProg
  | 0, _ => ret 0
  | k+1, n => memo1 n (ifS (ret (decide (n = 0))) (ret 0)
      (appS (ret (fun xs : List ℕ => ret (1 + xs.sum)))
        (mapS (fibSumAux k) (List.range (n-1)))))

theorem fibSumAux_correct (k n : ℕ) (hn : n ≤ k) :
    Rel Nat.fib Eq (Nat.fib n) (fibSumAux k n) := by
  induction k generalizing n with
  | zero =>
    have : n = 0 := by omega
    subst n
    exact rel_ret rfl
  | succ k ih =>
    rw [fibSumAux]
    apply rel_memo1
    cases n with
    | zero => exact rel_ret rfl
    | succ n =>
      have hm := rel_map_eq (g := Nat.fib) (p := fibSumAux k) (List.range n)
        (fun i hi => ih i (by have := List.mem_range.mp hi; omega))
      rw [fib_sum]
      change Rel Nat.fib Eq _ (bindS (mapS (fibSumAux k) (List.range n)) (fun xs => ret (1 + xs.sum)))
      exact rel_bind hm (fun _ he => rel_ret (congrArg (fun xs : List ℕ => 1 + xs.sum) he))

def fibSum (n : ℕ) : FibProg := fibSumAux n n

theorem fibSum_correct (n : ℕ) : (fibSum n empty).1 = Nat.fib n :=
  rel_empty (fibSumAux_correct n n le_rfl)

/-! ## 18.4 Bellman–Ford

There are n+1 vertices. The input hypothesis excluding negative infinity is
encoded by the weight type. An absent edge has cost ⊤. A candidate walk ending
away from the sink also costs ⊤, which does not improve the minimum.
-/

namespace BellmanFord

abbrev Weight := WithTop ℤ
abbrev Vertex (n : ℕ) := Fin (n+1)
abbrev Graph (n : ℕ) := Vertex n → Vertex n → Weight
variable {n : ℕ} (W : Graph n) (t : Vertex n)

def total : List (Vertex n) → Weight
  | [] => ⊤
  | [v] => if t = v then 0 else ⊤
  | v :: w :: xs => W v w + total (w :: xs)

/-- Cost of the indicated prefix, including its last edge into v. -/
def costTo (v : Vertex n) : List (Vertex n) → Weight
  | [] => 0
  | x :: xs => W x (xs.headD v) + costTo v xs

theorem total_append (p : List (Vertex n)) (v : Vertex n) (xs : List (Vertex n)) :
    total W t (p ++ v :: xs) = costTo W v p + total W t (v :: xs) := by
  induction p with
  | nil => simp [costTo]
  | cons a p ih =>
    rw [List.cons_append, costTo, add_assoc, ← ih]
    cases p <;> rfl

def NegativeCycle : Prop :=
  ∃ (v : Vertex n) (loopTail rest : List (Vertex n)),
    costTo W v (v :: loopTail) < 0 ∧ total W t (v :: rest) ≠ ⊤

def best (d : Weight) (xs : List Weight) : Weight := xs.foldr min d

theorem best_base (d : Weight) (xs : List Weight) : best d xs ≤ d := by
  induction xs with
  | nil => exact le_rfl
  | cons _ _ ih => exact (min_le_right _ _).trans ih

theorem best_mem {x : Weight} (d : Weight) {xs : List Weight} (hx : x ∈ xs) :
    best d xs ≤ x := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem best_cases (d : Weight) (xs : List Weight) : best d xs = d ∨ best d xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a xs ih =>
    change min a (best d xs) = d ∨ min a (best d xs) ∈ a :: xs
    rcases le_total a (best d xs) with h | h
    · rw [min_eq_left h]; exact Or.inr (.head _)
    · rw [min_eq_right h]
      exact ih.imp_right (List.mem_cons_of_mem _)

def bf : ℕ → Vertex n → Weight
  | 0, v => if t = v then 0 else ⊤
  | i+1, v => best (bf i v) ((List.finRange (n+1)).map (fun w => W v w + bf i w))

theorem bf_decreases (i : ℕ) (v : Vertex n) : bf W t (i+1) v ≤ bf W t i v :=
  best_base _ _

theorem bf_edge (i : ℕ) (v w : Vertex n) : bf W t (i+1) v ≤ W v w + bf W t i w :=
  best_mem _ (List.mem_map.mpr ⟨w, by simp, rfl⟩)

theorem bf_lower (i : ℕ) (v : Vertex n) (xs : List (Vertex n)) (h : xs.length ≤ i) :
    bf W t i v ≤ total W t (v :: xs) := by
  induction i generalizing v xs with
  | zero =>
    have : xs = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)
    subst xs
    exact le_rfl
  | succ i ih =>
    cases xs with
    | nil => exact (bf_decreases W t i v).trans (ih v [] (Nat.zero_le _))
    | cons w xs =>
      rw [total]
      exact (bf_edge W t i v w).trans (add_le_add_left (ih w xs (Nat.le_of_succ_le_succ h)) _)

theorem bf_attained (i : ℕ) (v : Vertex n) :
    ∃ xs : List (Vertex n), xs.length ≤ i ∧ bf W t i v = total W t (v :: xs) := by
  induction i generalizing v with
  | zero => exact ⟨[], le_rfl, rfl⟩
  | succ i ih =>
    rw [bf]
    rcases best_cases (bf W t i v)
        ((List.finRange (n+1)).map (fun w => W v w + bf W t i w)) with h | h
    · obtain ⟨xs, hx, he⟩ := ih v
      exact ⟨xs, Nat.le_succ_of_le hx, h.trans he⟩
    · obtain ⟨w, _, he⟩ := List.mem_map.mp h
      obtain ⟨xs, hx, hxs⟩ := ih w
      exact ⟨w :: xs, Nat.succ_le_succ hx, he.symm.trans (by rw [total, ← hxs])⟩

/-- OPT is specified independently by the minimum over walks of bounded length. -/
def IsOPT (i : ℕ) (v : Vertex n) (d : Weight) : Prop :=
  (∃ xs : List (Vertex n), xs.length ≤ i ∧ d = total W t (v :: xs)) ∧
  ∀ xs : List (Vertex n), xs.length ≤ i → d ≤ total W t (v :: xs)

theorem bf_isOPT (i : ℕ) (v : Vertex n) : IsOPT W t i v (bf W t i v) :=
  ⟨bf_attained W t i v, bf_lower W t i v⟩

noncomputable def OPT (i : ℕ) (v : Vertex n) : Weight :=
  Classical.choose (show ∃ d, IsOPT W t i v d from ⟨_, bf_isOPT W t i v⟩)

theorem bf_eq_OPT (i : ℕ) (v : Vertex n) : bf W t i v = OPT W t i v := by
  have p : IsOPT W t i v (OPT W t i v) := Classical.choose_spec
    (show ∃ d, IsOPT W t i v d from ⟨_, bf_isOPT W t i v⟩)
  obtain ⟨xs, hx, ex⟩ := p.1
  obtain ⟨ys, hy, ey⟩ := bf_attained W t i v
  exact le_antisymm ((bf_lower W t i v xs hx).trans ex.ge) ((p.2 ys hy).trans ey.ge)

theorem OPT_succ (i : ℕ) (v : Vertex n) :
    OPT W t (i+1) v = best (OPT W t i v)
      ((List.finRange (n+1)).map (fun w => W v w + OPT W t i w)) := by
  simp only [← bf_eq_OPT]
  rfl

/-! ### 18.4.2 Negative cycles -/

theorem duplicate {xs : List V} (h : ¬ xs.Nodup) :
    ∃ (p : List V) (x : V) (loopTail s : List V), xs = p ++ ((x :: loopTail) ++ x :: s) := by
  induction xs with
  | nil => exact (h List.nodup_nil).elim
  | cons a xs ih =>
    by_cases ha : a ∈ xs
    · obtain ⟨q,s,hq⟩ := List.append_of_mem ha
      exact ⟨[], a, q, s, by rw [hq]; rfl⟩
    · obtain ⟨p,x,q,s,he⟩ := ih (fun hx => h (List.nodup_cons.mpr ⟨ha,hx⟩))
      exact ⟨a :: p, x, q, s, by rw [he]; rfl⟩

theorem shorten (hc : ¬NegativeCycle W t) (v : Vertex n) (xs : List (Vertex n))
    (h : n < xs.length) :
    ∃ ys : List (Vertex n), ys.length < xs.length ∧
      total W t (v :: ys) ≤ total W t (v :: xs) := by
  have hn : ¬(v :: xs).Nodup := by
    intro ht
    have := ht.length_le_card
    simp only [Vertex, List.length_cons, Fintype.card_fin] at this
    omega
  obtain ⟨p,x,q,s,he⟩ := duplicate hn
  have hs : total W t (x :: s) ≤ costTo W x (x :: q) + total W t (x :: s) := by
    by_cases e : total W t (x :: s) = ⊤
    · simp [e]
    have hn' : 0 ≤ costTo W x (x :: q) := le_of_not_gt fun h' => hc ⟨x,q,s,h',e⟩
    simpa only [zero_add] using add_le_add_right hn' (total W t (x :: s))
  have hshort : total W t (p ++ x :: s) ≤ total W t (v :: xs) := by
    rw [he, total_append, List.cons_append, total_append]
    have hloop := total_append W t (x :: q) x s
    rw [List.cons_append] at hloop
    rw [hloop]
    exact add_le_add_left hs _
  cases p with
  | nil =>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at he
    rw [he.1] at hshort
    exact ⟨s, by rw [he.2, List.length_append, List.length_cons]; omega, by rwa [he.1]⟩
  | cons y p =>
    simp only [List.cons_append, List.cons.injEq] at he
    exact ⟨p ++ x :: s, by rw [he.2]; simp only [List.length_append, List.length_cons]; omega,
      by rw [he.1] at hshort ⊢; exact hshort⟩

def Stable : Prop := ∀ v, bf W t n v = bf W t (n+1) v

theorem stable_of_no_cycle (hc : ¬ NegativeCycle W t) : Stable W t := by
  intro v
  refine le_antisymm ?_ (bf_decreases W t n v)
  obtain ⟨xs,hx,he⟩ := bf_attained W t (n+1) v
  rw [he]
  by_cases h : xs.length ≤ n
  · exact bf_lower W t n v xs h
  · obtain ⟨ys,hy,hc'⟩ := shorten W t hc v xs (by omega)
    exact (bf_lower W t n v ys (by omega)).trans hc'

theorem stable_lower (hs : Stable W t) (v : Vertex n) (xs : List (Vertex n)) :
    bf W t n v ≤ total W t (v :: xs) := by
  induction xs generalizing v with
  | nil => exact bf_lower W t n v [] (Nat.zero_le _)
  | cons w xs ih =>
    rw [hs v, total]
    exact (bf_edge W t n v w).trans (add_le_add_left (ih w) _)

theorem no_cycle_of_stable (hs : Stable W t) : ¬ NegativeCycle W t := by
  rintro ⟨v,q,s,hq,hr⟩
  have hfin : bf W t n v ≠ ⊤ := by
    intro e
    exact hr (top_unique (e ▸ stable_lower W t hs v s))
  obtain ⟨xs,_,he⟩ := bf_attained W t n v
  have hp := stable_lower W t hs v (q ++ v :: xs)
  have hc := total_append W t (v :: q) v xs
  rw [List.cons_append] at hc
  rw [hc, ← he] at hp
  have hlt := WithTop.add_lt_add_right hfin hq
  rw [zero_add] at hlt
  exact hlt.not_ge hp

theorem negative_cycle_iff :
    NegativeCycle W t ↔ ∃ v, OPT W t (n+1) v < OPT W t n v := by
  simp only [← bf_eq_OPT]
  constructor
  · intro hn
    by_contra h
    apply no_cycle_of_stable W t _ hn
    exact fun v => le_antisymm (le_of_not_gt fun h' => h ⟨v,h'⟩) (bf_decreases W t n v)
  · rintro ⟨v,h⟩
    by_contra hc
    exact h.ne (stable_of_no_cycle W t hc v).symm

def row (i : ℕ) := (List.finRange (n+1)).map (bf W t i)

theorem row_eq_iff : row W t n = row W t (n+1) ↔ Stable W t := by
  rw [row, row, List.map_inj_left]
  simp [Stable]

def bellman_ford : Option (List Weight) :=
  if row W t n = row W t (n+1) then some (row W t n) else none

theorem bellman_ford_none : bellman_ford W t = none ↔ NegativeCycle W t := by
  unfold bellman_ford
  split
  · next h =>
    exact iff_of_false (by simp) (no_cycle_of_stable W t ((row_eq_iff W t).mp h))
  · next h =>
    have : NegativeCycle W t := by
      by_contra hn
      exact h ((row_eq_iff W t).mpr (stable_of_no_cycle W t hn))
    exact iff_of_true rfl this

theorem bellman_ford_shortest (hc : ¬ NegativeCycle W t) :
    bellman_ford W t = some (row W t n) ∧
    ∀ v, (∃ xs, bf W t n v = total W t (v :: xs)) ∧ ∀ ys, bf W t n v ≤ total W t (v :: ys) := by
  have hs := stable_of_no_cycle W t hc
  refine ⟨if_pos ((row_eq_iff W t).mpr hs), fun v => ⟨?_, stable_lower W t hs v⟩⟩
  obtain ⟨xs,_,he⟩ := bf_attained W t n v
  exact ⟨xs,he⟩

/-! Each cache entry is indexed by the edge budget and the vertex. -/

abbrev Table (n : ℕ) := Mem (ℕ × Vertex n) Weight

def value (key : ℕ × Vertex n) : Weight := bf W t key.1 key.2

def bfM : ℕ → Vertex n → Prog (Table n) Weight
  | 0, v => memo (0,v) (ret (if t = v then 0 else ⊤))
  | i+1, v => memo (i+1,v) (bindS (bfM i v) fun d =>
      bindS (mapS (fun w => bindS (bfM i w) fun y => ret (W v w + y))
        (List.finRange (n+1))) fun ys => ret (best d ys))

theorem bfM_correct (i : ℕ) (v : Vertex n) :
    Rel (value W t) Eq (bf W t i v) (bfM W t i v) := by
  induction i generalizing v with
  | zero => exact rel_memo (k := (0,v)) (rel_ret rfl)
  | succ i ih =>
    rw [bfM]
    apply rel_memo (k := (i+1,v))
    have hm := rel_map_eq (g := fun w => W v w + bf W t i w)
      (p := fun w => bindS (bfM W t i w) fun y => ret (W v w + y))
      (f := value W t) (List.finRange (n+1)) (fun w _ =>
        rel_bind (ih w) fun _ e => rel_ret (congrArg (W v w + ·) e))
    exact rel_bind (ih v) fun _ e => rel_bind hm fun _ e' => rel_ret (congrArg₂ best e e')

def rowM (i : ℕ) : Prog (Table n) (List Weight) :=
  mapS (bfM W t i) (List.finRange (n+1))

theorem rowM_correct (i : ℕ) : Rel (value W t) Eq (row W t i) (rowM W t i) :=
  rel_map_eq _ (fun v _ => bfM_correct W t i v)

def bellman_fordM : Prog (Table n) (Option (List Weight)) :=
  bindS (mapS (rowM W t) (List.range (n+1))) fun _ =>
    bindS (rowM W t n) fun xs =>
      bindS (rowM W t (n+1)) fun ys => ret (if xs = ys then some xs else none)

theorem bellman_fordM_correct :
    Rel (value W t) Eq (bellman_ford W t) (bellman_fordM W t) := by
  have hm := rel_map_eq (g := row W t) (p := rowM W t) (List.range (n+1))
    (fun i _ => rowM_correct W t i)
  refine rel_bind hm fun _ _ => rel_bind (rowM_correct W t n) fun xs hx =>
    rel_bind (rowM_correct W t (n+1)) fun ys hy => rel_ret ?_
  rw [← hx, ← hy]
  rfl

theorem bellman_fordM_empty : (bellman_fordM W t empty).1 = bellman_ford W t :=
  rel_empty (bellman_fordM_correct W t)

end BellmanFord
end General

/-! ## 18.5 Optimal binary search trees

Intervals include both endpoints and may start below zero. The choice operation
takes the greatest minimizing key, as required by the optimization in §18.5.3.
-/

namespace OptimalBST

open FunctionalAlgorithms.BinaryTrees
abbrev BST := BinaryTrees.Tree ℤ
abbrev Weights := ℤ → ℤ → ℕ

def keys (i j : ℤ) : List ℤ :=
  if i ≤ j then i :: keys (i+1) j else []
termination_by (j + 1 - i).toNat
decreasing_by omega

theorem keys_empty {i j : ℤ} (h : j < i) : keys i j = [] := by
  rw [keys, if_neg (by omega)]

theorem keys_cons {i j : ℤ} (h : i ≤ j) : keys i j = i :: keys (i+1) j := by
  rw [keys, if_pos h]

theorem keys_nonempty {i j : ℤ} (h : i ≤ j) : keys i j ≠ [] := by
  rw [keys_cons h]
  simp

theorem keys_mem {i j k : ℤ} : k ∈ keys i j ↔ i ≤ k ∧ k ≤ j := by
  by_cases h : i ≤ j
  · rw [keys_cons h, List.mem_cons, keys_mem (i := i+1)]
    omega
  · rw [keys_empty (by omega)]
    exact iff_of_false (by simp) (by omega)
termination_by (j + 1 - i).toNat
decreasing_by omega

theorem keys_append (i k j : ℤ) (hi : i ≤ k) (hj : k ≤ j + 1) :
    keys i j = keys i (k-1) ++ keys k j := by
  by_cases h : i = k
  · subst k
    rw [keys_empty (show i - 1 < i by omega), List.nil_append]
  · rw [keys_cons (show i ≤ j by omega), keys_cons (show i ≤ k-1 by omega),
      List.cons_append, keys_append (i+1) k j (by omega) hj]
termination_by (k - i).toNat
decreasing_by omega

theorem keys_split (i k j : ℤ) (hi : i ≤ k) (hj : k ≤ j) :
    keys i j = keys i (k-1) ++ k :: keys (k+1) j := by
  rw [keys_append i k j hi (by omega), keys_cons hj]

theorem keys_decompose {i j k : ℤ} {l r : List ℤ} (he : l ++ k :: r = keys i j) :
    i ≤ k ∧ k ≤ j ∧ l = keys i (k-1) ∧ r = keys (k+1) j := by
  induction l generalizing i with
  | nil =>
    have h : i ≤ j := by
      by_contra ht
      rw [keys_empty (by omega)] at he
      simp at he
    rw [keys_cons h, List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, e⟩ := he
    exact ⟨le_rfl, h, (keys_empty (by omega)).symm, e⟩
  | cons a l ih =>
    have h : i ≤ j := by
      by_contra ht
      rw [keys_empty (by omega)] at he
      simp at he
    rw [keys_cons h, List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, e⟩ := he
    obtain ⟨hl,hr,el,er⟩ := ih e
    exact ⟨by omega, hr, by rw [keys_cons (by omega : a ≤ k-1), el], er⟩

def W (p : ℤ → ℕ) (i j : ℤ) : ℕ := ((keys i j).map p).sum

theorem W_split (p : ℤ → ℕ) (i k j : ℤ) (hi : i ≤ k) (hj : k ≤ j+1) :
    W p i j = W p i (k-1) + W p k j := by
  unfold W
  rw [keys_append i k j hi hj, List.map_append, List.sum_append]

theorem W_step (p : ℤ → ℕ) (i j : ℤ) (h : i ≤ j) :
    W p i j = W p i (j-1) + p j := by
  rw [W_split p i j j h (by omega)]
  have he : keys j j = [j] := by
    rw [keys_cons (le_refl j), keys_empty (by omega)]
  simp [W, he]

theorem W_mono (p : ℤ → ℕ) (a b c d : ℤ) (h₁ : a ≤ b) (h₂ : b ≤ c) (h₃ : c ≤ d) :
    W p b c ≤ W p a d := by
  have ha := W_split p a b d h₁ (by omega)
  have hb := W_split p b (c+1) d (by omega) (by omega)
  rw [show c + 1 - 1 = c by omega] at hb
  omega

theorem W_quad (p : ℤ → ℕ) (a b c d : ℤ) (h₁ : a ≤ b) (h₂ : b ≤ c+1) (h₃ : c ≤ d) :
    W p a c + W p b d = W p a d + W p b c := by
  have ha := W_split p a b c h₁ h₂
  have hb := W_split p a b d h₁ (by omega)
  omega

theorem keys_nodup (i j : ℤ) : (keys i j).Nodup := by
  by_cases h : i ≤ j
  · rw [keys_cons h, List.nodup_cons, keys_mem]
    exact ⟨by omega, keys_nodup (i+1) j⟩
  · rw [keys_empty (by omega)]
    exact List.nodup_nil
termination_by (j+1-i).toNat
decreasing_by omega

theorem W_eq_sum (p : ℤ → ℕ) (i j : ℤ) : W p i j = ∑ k ∈ Finset.Icc i j, p k := by
  have he : Finset.Icc i j = (keys i j).toFinset := by
    ext k
    rw [List.mem_toFinset, keys_mem, Finset.mem_Icc]
  rw [he, List.sum_toFinset p (keys_nodup i j)]
  rfl

theorem mem_label_set {t : BST} {x : ℤ} :
    x ∈ (inorder t).toFinset ↔ x ∈ set_tree t := by rw [List.mem_toFinset, mem_inorder]

def cost (p : ℤ → ℕ) : BST → ℕ
  | .leaf => 0
  | .node l k r => (inorder l).toFinset.sum p + cost p l + p k + cost p r +
      (inorder r).toFinset.sum p

def wpl (w : Weights) (i j : ℤ) : BST → ℕ
  | .leaf => 0
  | .node l k r => wpl w i (k-1) l + wpl w (k+1) j r + w i j

theorem wpl_eq_cost (p : ℤ → ℕ) {i j : ℤ} {t : BST} (h : inorder t = keys i j) :
    wpl (W p) i j t = cost p t := by
  induction t generalizing i j with
  | leaf => rfl
  | node l k r il ir =>
    rw [inorder] at h
    obtain ⟨_,_,el,er⟩ := keys_decompose h
    have dl : (inorder l).Nodup := el.symm ▸ keys_nodup i (k-1)
    have dr : (inorder r).Nodup := er.symm ▸ keys_nodup (k+1) j
    rw [wpl, il el, ir er, cost, List.sum_toFinset p dl, List.sum_toFinset p dr,
      W, ← h, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons]
    omega

/-- Minimize the numerical score and favor greater keys on ties. -/
def choose (f : ℤ → ℕ) : List ℤ → ℤ
  | [] => 0
  | [x] => x
  | x :: y :: xs =>
    let z := choose f (y :: xs)
    if f x < f z ∨ (f x = f z ∧ z ≤ x) then x else z

theorem choose_spec (f : ℤ → ℕ) (xs : List ℤ) (hn : xs ≠ []) :
    choose f xs ∈ xs ∧ ∀ x ∈ xs, f (choose f xs) ≤ f x ∧
      (choose f xs < x → f (choose f xs) < f x) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp [choose]
    | cons y ys =>
      obtain ⟨hm, hi⟩ := ih (by simp)
      rw [choose]
      split
      · refine ⟨List.mem_cons_self, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · exact ⟨le_rfl, by omega⟩
        · have := hi a h; omega
      · refine ⟨List.mem_cons_of_mem _ hm, ?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | h
        · omega
        · exact hi a h

theorem choose_congr {f g : ℤ → ℕ} (xs : List ℤ) (h : ∀ x ∈ xs, f x = g x) :
    choose f xs = choose g xs := by
  by_cases hn : xs = []
  · subst xs; rfl
  obtain ⟨hf, pf⟩ := choose_spec f xs hn
  obtain ⟨hg, pg⟩ := choose_spec g xs hn
  have a := pf _ hg
  have b := pg _ hf
  rw [h _ hf, h _ hg] at a
  omega

def score (w c : Weights) (i j k : ℤ) := c i (k-1) + c (k+1) j + w i j

def step (w c : Weights) (i j : ℤ) : ℕ :=
  if i ≤ j then score w c i j (choose (score w c i j) (keys i j)) else 0

def iterateCost (w : Weights) : ℕ → Weights
  | 0 => fun _ _ => 0
  | d+1 => step w (iterateCost w d)

def min_wpl (w : Weights) (i j : ℤ) := iterateCost w (j+1-i).toNat i j

def R (w : Weights) (i j : ℤ) := choose (score w (min_wpl w) i j) (keys i j)

theorem step_congr (w c d : Weights) (i j : ℤ)
    (h : ∀ k ∈ keys i j, score w c i j k = score w d i j k) : step w c i j = step w d i j := by
  unfold step
  split
  · next hi =>
    rw [choose_congr _ h]
    exact h _ (choose_spec _ _ (keys_nonempty hi)).1
  · rfl

theorem iterateCost_empty (w : Weights) (d : ℕ) {i j : ℤ} (h : j < i) :
    iterateCost w d i j = 0 := by
  cases d with
  | zero => rfl
  | succ d => rw [iterateCost, step, if_neg (by omega)]

theorem iterateCost_stable (w : Weights) (d e : ℕ) (i j : ℤ)
    (hd : j+1-i ≤ d) (he : j+1-i ≤ e) : iterateCost w d i j = iterateCost w e i j := by
  induction d generalizing e i j with
  | zero =>
    rw [iterateCost_empty _ _ (by omega), iterateCost_empty _ _ (by omega)]
  | succ d ih =>
    cases e with
    | zero => rw [iterateCost_empty _ _ (by omega), iterateCost_empty _ _ (by omega)]
    | succ e =>
      rw [iterateCost, iterateCost]
      apply step_congr
      intro k hk
      obtain ⟨hl,hr⟩ := keys_mem.mp hk
      rw [score, score, ih e i (k-1) (by omega) (by omega), ih e (k+1) j (by omega) (by omega)]

theorem min_wpl_eq (w : Weights) (i j : ℤ) :
    min_wpl w i j = step w (min_wpl w) i j := by
  let d := (j + 1 - i).toNat
  have he : min_wpl w i j = iterateCost w (d+1) i j :=
    iterateCost_stable w d (d+1) i j (by unfold d; omega) (by unfold d; omega)
  rw [he, iterateCost]
  apply step_congr
  intro k hk
  obtain ⟨hl,hr⟩ := keys_mem.mp hk
  unfold score min_wpl
  rw [iterateCost_stable w d (k-1+1-i).toNat i (k-1) (by unfold d; omega) (by omega),
    iterateCost_stable w d (j+1-(k+1)).toNat (k+1) j (by unfold d; omega) (by omega)]

theorem root_spec (w : Weights) (i j : ℤ) (h : i ≤ j) :
    i ≤ R w i j ∧ R w i j ≤ j ∧ min_wpl w i j =
      min_wpl w i (R w i j - 1) + min_wpl w (R w i j + 1) j + w i j := by
  have hr : R w i j ∈ keys i j := (choose_spec _ _ (keys_nonempty h)).1
  obtain ⟨hl,hu⟩ := keys_mem.mp hr
  refine ⟨hl,hu,?_⟩
  rw [min_wpl_eq w i j, step, if_pos h]
  rfl

theorem root_bound (w : Weights) (i j k : ℤ) (hi : i ≤ k) (hj : k ≤ j) :
    min_wpl w i j ≤ min_wpl w i (k-1) + min_wpl w (k+1) j + w i j := by
  rw [(root_spec w i j (hi.trans hj)).2.2]
  exact ((choose_spec (score w (min_wpl w) i j) _ (keys_nonempty (hi.trans hj))).2
    k (keys_mem.mpr ⟨hi,hj⟩)).1

theorem root_strict (w : Weights) (i j k : ℤ) (hi : i ≤ k) (hj : k ≤ j) (hk : R w i j < k) :
    min_wpl w i j < min_wpl w i (k-1) + min_wpl w (k+1) j + w i j := by
  rw [(root_spec w i j (hi.trans hj)).2.2]
  exact ((choose_spec (score w (min_wpl w) i j) _ (keys_nonempty (hi.trans hj))).2
    k (keys_mem.mpr ⟨hi,hj⟩)).2 hk

def opt_bst (w : Weights) (i j : ℤ) : BST :=
  if i ≤ j then
    let k := R w i j
    .node (opt_bst w i (k-1)) k (opt_bst w (k+1) j)
  else .leaf
termination_by (j+1-i).toNat
decreasing_by
  all_goals
    obtain ⟨hl,hr,_⟩ := root_spec w i j (by assumption)
    omega

theorem min_wpl_lower (w : Weights) {i j : ℤ} {t : BST} (h : inorder t = keys i j) :
    min_wpl w i j ≤ wpl w i j t := by
  induction t generalizing i j with
  | leaf =>
    have he : j < i := lt_of_not_ge (fun h' => keys_nonempty h' h.symm)
    rw [min_wpl_eq, step, if_neg (by omega), wpl]
  | node l k r il ir =>
    rw [inorder] at h
    obtain ⟨hl,hr,el,er⟩ := keys_decompose h
    rw [wpl]
    exact (root_bound w i j k hl hr).trans
      (Nat.add_le_add_right (Nat.add_le_add (il el) (ir er)) _)

theorem opt_bst_spec (w : Weights) (i j : ℤ) :
    inorder (opt_bst w i j) = keys i j ∧ wpl w i j (opt_bst w i j) = min_wpl w i j := by
  rw [opt_bst]
  split
  · next h =>
    obtain ⟨hl,hr,he⟩ := root_spec w i j h
    obtain ⟨li,lc⟩ := opt_bst_spec w i (R w i j - 1)
    obtain ⟨ri,rc⟩ := opt_bst_spec w (R w i j + 1) j
    simp only [inorder, wpl, li, lc, ri, rc]
    exact ⟨(keys_split _ _ _ hl hr).symm, he.symm⟩
  · next h =>
    rw [keys_empty (by omega), min_wpl_eq, step, if_neg h]
    exact ⟨rfl,rfl⟩
termination_by (j+1-i).toNat
decreasing_by all_goals omega

theorem min_wpl_le_cost (p : ℤ → ℕ) {i j : ℤ} {t : BST} (h : inorder t = keys i j) :
    min_wpl (W p) i j ≤ cost p t := by
  rw [← wpl_eq_cost p h]
  exact min_wpl_lower _ h

theorem cost_opt_bst (p : ℤ → ℕ) (i j : ℤ) :
    cost p (opt_bst (W p) i j) = min_wpl (W p) i j := by
  obtain ⟨hi,hc⟩ := opt_bst_spec (W p) i j
  rw [← wpl_eq_cost p hi, hc]

theorem optimal_roots_monotone (p : ℤ → ℕ) (i j : ℤ) (h : i < j) :
    R (W p) i (j-1) ≤ R (W p) i j ∧ R (W p) i j ≤ R (W p) (i+1) j :=
  root_mono _ _ _ (root_bound _) (root_spec _) (root_strict _) (W_mono p) (W_quad p) i j h

/-! ### 18.5.2 Memoizing the interval weights -/

abbrev Interval := ℤ × ℤ
abbrev WeightTable := Mem Interval ℕ

def uncurryW (w : Weights) (x : Interval) := w x.1 x.2

def weightM (p : ℤ → ℕ) (i j : ℤ) : Prog WeightTable ℕ :=
  memo (i,j) (if i ≤ j then bindS (weightM p i (j-1)) (fun s => ret (s + p j)) else ret 0)
termination_by (j+1-i).toNat
decreasing_by omega

theorem weightM_correct (p : ℤ → ℕ) (i j : ℤ) :
    Rel (uncurryW (W p)) Eq (W p i j) (weightM p i j) := by
  rw [weightM]
  apply rel_memo (k := (i,j))
  change Rel _ Eq (W p i j) _
  split
  · next h =>
    rw [W_step p i j h]
    exact rel_bind (weightM_correct p i (j-1)) fun _ e =>
      rel_ret (congrArg (· + p j) e)
  · next h =>
    have he : W p i j = 0 := by simp [W, keys_empty (by omega : j < i)]
    rw [he]
    exact rel_ret rfl
termination_by (j+1-i).toNat
decreasing_by omega

def compute_W (p : ℤ → ℕ) (n : ℤ) : WeightTable :=
  (mapS (fun i => weightM p i n) (keys 0 n) empty).2

theorem compute_W_consistent (p : ℤ → ℕ) (n : ℤ) :
    cmem (uncurryW (W p)) (compute_W p n) :=
  (rel_map_eq (g := fun i => W p i n) (p := fun i => weightM p i n) (keys 0 n)
    (fun i _ => weightM_correct p i n) empty (cmem_empty _)).2

def cachedW (p : ℤ → ℕ) (n i j : ℤ) : ℕ :=
  match compute_W p n (i,j) with
  | none => W p i j
  | some x => x

theorem cachedW_eq (p : ℤ → ℕ) (n : ℤ) : cachedW p n = W p := by
  funext i j
  unfold cachedW
  cases h : compute_W p n (i,j) with
  | none => rfl
  | some x => exact (compute_W_consistent p n (i,j) x h).symm

/-! ### 18.5.3 Restricting the roots considered by the recurrence

The same state program implements full search and Knuth's restricted search.
Each entry stores the achieved weight and a realizing tree. Choices always
break equal-cost ties in favor of the largest root.
-/

abbrev Plan := ℕ × BST
abbrev PlanTable := Mem Interval Plan

def solution (w : Weights) (x : Interval) : Plan :=
  (min_wpl w x.1 x.2, opt_bst w x.1 x.2)

def rootKey : BST → ℤ
  | .leaf => 0
  | .node _ k _ => k

theorem rootKey_opt (w : Weights) (i j : ℤ) (h : i ≤ j) :
    rootKey (opt_bst w i j) = R w i j := by
  rw [opt_bst, if_pos h]
  rfl

def candidate (w : Weights) (i j k : ℤ) : Plan :=
  (score w (min_wpl w) i j k, .node (opt_bst w i (k-1)) k (opt_bst w (k+1) j))

def selectPlan (ps : List (ℤ × Plan)) (k : ℤ) : Plan :=
  (ps.lookup k).getD (0, .leaf)

theorem selectPlan_map (f : ℤ → Plan) (ks : List ℤ) {k : ℤ} (h : k ∈ ks) :
    selectPlan (ks.map (fun x => (x,f x))) k = f k := by
  induction ks with
  | nil => contradiction
  | cons a xs ih =>
    by_cases ha : k = a
    · subst k
      simp [selectPlan]
    · have h' : k ∈ xs := (List.mem_cons.mp h).resolve_left ha
      have hka : (k == a) = false := by simp [ha]
      simpa [selectPlan, List.lookup, hka] using ih h'

def pick (ks : List ℤ) (ps : List (ℤ × Plan)) : Plan :=
  selectPlan ps (choose (fun k => (selectPlan ps k).1) ks)

def Window (w : Weights) (i j : ℤ) (ks : List ℤ) : Prop :=
  R w i j ∈ ks ∧ ∀ k ∈ ks, i ≤ k ∧ k ≤ j

theorem choose_window (w : Weights) (i j : ℤ) (ks : List ℤ) (hw : Window w i j ks) :
    choose (score w (min_wpl w) i j) ks = R w i j := by
  let f := score w (min_wpl w) i j
  have hn : ks ≠ [] := by intro e; have h := hw.1; rw [e] at h; contradiction
  obtain ⟨hl,hu⟩ := hw.2 _ hw.1
  obtain ⟨hm,hp⟩ := choose_spec f ks hn
  have hc := hp _ hw.1
  have hd := (choose_spec f _ (keys_nonempty (hl.trans hu))).2 _
    (keys_mem.mpr (hw.2 _ hm))
  change choose f ks = choose f (keys i j)
  change f (choose f ks) ≤ f (choose f (keys i j)) ∧
    (choose f ks < choose f (keys i j) → f (choose f ks) < f (choose f (keys i j))) at hc
  omega

theorem pick_correct (w : Weights) (i j : ℤ) (ks : List ℤ) (hw : Window w i j ks) :
    pick ks (ks.map (fun k => (k,candidate w i j k))) = solution w (i,j) := by
  obtain ⟨hl,hu⟩ := hw.2 _ hw.1
  have hij := hl.trans hu
  unfold pick
  have he : ∀ k ∈ ks, (selectPlan (ks.map (fun k => (k,candidate w i j k))) k).1 =
      score w (min_wpl w) i j k := by
    intro k hk
    rw [selectPlan_map _ _ hk]
    rfl
  rw [choose_congr _ he, choose_window w i j ks hw, selectPlan_map _ _ hw.1]
  change candidate w i j (R w i j) = (min_wpl w i j, opt_bst w i j)
  rw [opt_bst, if_pos hij]
  exact Prod.ext (root_spec w i j hij).2.2.symm rfl

def windowM (fast : Bool) (solve : ℤ → ℤ → Prog PlanTable Plan) (i j : ℤ) :
    Prog PlanTable (List ℤ) :=
  if fast = true ∧ i < j then
    bindS (solve i (j-1)) fun a =>
      bindS (solve (i+1) j) fun b => ret (keys (rootKey a.2) (rootKey b.2))
  else ret (keys i j)

def candidateM (w : Weights) (solve : ℤ → ℤ → Prog PlanTable Plan) (i j k : ℤ) :
    Prog PlanTable (ℤ × Plan) :=
  bindS (solve i (k-1)) fun a =>
    bindS (solve (k+1) j) fun b => ret (k, a.1 + b.1 + w i j, .node a.2 k b.2)

def solveM (w : Weights) (fast : Bool) : ℕ → ℤ → ℤ → Prog PlanTable Plan
  | 0, _, _ => ret (0, .leaf)
  | d+1, i, j => memo (i,j) (if i ≤ j then
      bindS (windowM fast (solveM w fast d) i j) fun ks =>
        bindS (mapS (candidateM w (solveM w fast d) i j) ks) fun ps => ret (pick ks ps)
    else ret (0, .leaf))

def MonotoneRoots (w : Weights) : Prop :=
  ∀ i j, i < j → R w i (j-1) ≤ R w i j ∧ R w i j ≤ R w (i+1) j

def Solves (w : Weights) (d : ℕ) (s : ℤ → ℤ → Prog PlanTable Plan) : Prop :=
  ∀ i j : ℤ, j+1-i ≤ d → Rel (solution w) Eq (solution w (i,j)) (s i j)

theorem windowM_correct {w : Weights} {d : ℕ} {s : ℤ → ℤ → Prog PlanTable Plan}
    (hs : Solves w d s) (fast : Bool) (hm : fast = true → MonotoneRoots w)
    (i j : ℤ) (h : i ≤ j) (hd : j-i ≤ d) :
    Rel (solution w) (fun _ ks => Window w i j ks) () (windowM fast s i j) := by
  unfold windowM
  split
  · next hfast =>
    refine rel_bind (hs i (j-1) (by omega)) fun a ha =>
      rel_bind (hs (i+1) j (by omega)) fun b hb => rel_ret ?_
    subst a b
    change Window w i j (keys (rootKey (opt_bst w i (j-1))) (rootKey (opt_bst w (i+1) j)))
    rw [rootKey_opt _ _ _ (by omega), rootKey_opt _ _ _ (by omega)]
    have hl := (root_spec w i (j-1) (by omega)).1
    have hu := (root_spec w (i+1) j (by omega)).2.1
    exact ⟨keys_mem.mpr (hm hfast.1 i j hfast.2),
      fun k hk => ⟨hl.trans (keys_mem.mp hk).1,(keys_mem.mp hk).2.trans hu⟩⟩
  · obtain ⟨hl,hu,_⟩ := root_spec w i j h
    exact rel_ret ⟨keys_mem.mpr ⟨hl,hu⟩,fun _ hk => keys_mem.mp hk⟩

theorem candidateM_correct {w : Weights} {d : ℕ} {s : ℤ → ℤ → Prog PlanTable Plan}
    (hs : Solves w d s) (i j k : ℤ) (hk : i ≤ k ∧ k ≤ j) (hd : j-i ≤ d) :
    Rel (solution w) Eq (k, candidate w i j k) (candidateM w s i j k) := by
  refine rel_bind (hs i (k-1) (by omega)) fun a ha =>
    rel_bind (hs (k+1) j (by omega)) fun b hb => rel_ret ?_
  subst a b
  rfl

theorem solution_empty (w : Weights) {i j : ℤ} (h : j < i) :
    solution w (i,j) = (0, .leaf) := by
  change (min_wpl w i j, opt_bst w i j) = _
  rw [min_wpl_eq, step, if_neg (by omega), opt_bst, if_neg (by omega)]

theorem solveM_correct (w : Weights) (fast : Bool) (hm : fast = true → MonotoneRoots w)
    (d : ℕ) : Solves w d (solveM w fast d) := by
  induction d with
  | zero =>
    intro i j h
    exact rel_ret (solution_empty w (by omega))
  | succ d ih =>
    intro i j h
    rw [solveM]
    apply rel_memo
    split
    · next hij =>
      refine rel_bind (windowM_correct ih fast hm i j hij (by omega)) fun ks hk => ?_
      have hc := rel_map_eq (g := fun k => (k, candidate w i j k)) (p := candidateM w (solveM w fast d) i j)
        ks (fun k h' => candidateM_correct ih i j k (hk.2 k h') (by omega))
      refine rel_bind hc fun ps hp => rel_ret ?_
      rw [← hp, pick_correct _ _ _ _ hk]
    · exact rel_ret (solution_empty w (by omega))

/-- Materialize the weight table once and consult it throughout the search. -/
def runPlan (p : ℤ → ℕ) (fast : Bool) (i j : ℤ) : Plan :=
  let cache := compute_W p j
  let w := fun a b => match cache (a,b) with
    | none => W p a b
    | some x => x
  (solveM w fast (j+1-i).toNat i j empty).1

theorem runPlan_correct (p : ℤ → ℕ) (fast : Bool) (i j : ℤ) :
    runPlan p fast i j = (min_wpl (W p) i j, opt_bst (W p) i j) := by
  change (solveM (cachedW p j) fast (j+1-i).toNat i j empty).1 = _
  rw [cachedW_eq]
  exact rel_empty (solveM_correct (W p) fast (fun _ => optimal_roots_monotone p)
    (j+1-i).toNat i j (by omega))

def opt_bst1 (p : ℤ → ℕ) (i j : ℤ) := (runPlan p false i j).2
def opt_bst2 (p : ℤ → ℕ) (i j : ℤ) := (runPlan p true i j).2

theorem opt_bst1_eq (p : ℤ → ℕ) (i j : ℤ) : opt_bst1 p i j = opt_bst (W p) i j :=
  congrArg Prod.snd (runPlan_correct p false i j)

theorem opt_bst2_eq (p : ℤ → ℕ) (i j : ℤ) : opt_bst2 p i j = opt_bst (W p) i j :=
  congrArg Prod.snd (runPlan_correct p true i j)

theorem opt_bst2_optimal (p : ℤ → ℕ) (i j : ℤ) :
    inorder (opt_bst2 p i j) = keys i j ∧
    ∀ t : BST, inorder t = keys i j → cost p (opt_bst2 p i j) ≤ cost p t := by
  rw [opt_bst2_eq, cost_opt_bst]
  exact ⟨(opt_bst_spec _ _ _).1, fun _ h => min_wpl_le_cost p h⟩

/-- Width of one non-singleton diagonal of Knuth's root windows (p. 207). -/
theorem diagonal_width (p : ℤ → ℕ) (d n : ℕ) (hd : 0 < d) (hn : d ≤ n) :
    ∑ i ∈ Finset.range (n-d+1),
      (R (W p) (i+1) (i+d) - R (W p) i (i+d-1) + 1) ≤ 2*(n:ℤ) :=
  root_windows_bound _ (fun i j h => ⟨(root_spec (W p) i j h).1,
    (root_spec (W p) i j h).2.1⟩) d n hd hn

/-- Total number of candidate roots on non-singleton intervals. This counts
window entries, without asserting a bound for machine-level cache operations. -/
theorem total_window_bound (p : ℤ → ℕ) (n : ℕ) :
    (∑ e ∈ Finset.range n, ∑ i ∈ Finset.range (n-(e+1)+1),
      (R (W p) (i+1) (i+(e+1 : ℕ)) - R (W p) i (i+(e+1 : ℕ)-1) + 1)) ≤
      (n : ℤ) * (2 * n) := by
  suffices ∀ m : ℕ, m ≤ n →
      (∑ e ∈ Finset.range m, ∑ i ∈ Finset.range (n-(e+1)+1),
        (R (W p) (i+1) (i+(e+1 : ℕ)) - R (W p) i (i+(e+1 : ℕ)-1) + 1)) ≤
        (m : ℤ) * (2 * n) from this n le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add (ih (by omega)) (diagonal_width p (m+1) n (by omega) hm)

end OptimalBST
end FunctionalAlgorithms.DynamicProgramming
