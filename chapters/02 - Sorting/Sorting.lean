import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.AddSub
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FunctionalAlgorithms.Sorting

variable {α : Type*} [LinearOrder α]

abbrev sorted (xs : List α) : Prop := xs.Pairwise (· ≤ ·)

abbrev mset {β : Type*} (xs : List β) : Multiset β := (xs : Multiset β)

abbrev mset_mset {β : Type*} (xss : List (List β)) : Multiset β := mset xss.flatten

def IsSorting (f : List α → List α) : Prop :=
  ∀ xs, mset (f xs) = mset xs ∧ sorted (f xs)

end FunctionalAlgorithms.Sorting


namespace FunctionalAlgorithms.Sorting

variable {α : Type*} [LinearOrder α]

/-! ## 2.1–2.2. Sorting and insertion sort

The two library algorithms below have precisely the chapter's defining equations.
The order test is non-strict, including when keys coincide.
-/

theorem sorted_nil : sorted ([] : List α) := List.Pairwise.nil

theorem sorted_cons (x : α) (xs : List α) :
    sorted (x :: xs) ↔ (∀ y ∈ xs, x ≤ y) ∧ sorted xs :=
  List.pairwise_cons

abbrev insort (x : α) (xs : List α) := List.orderedInsert (· ≤ ·) x xs

abbrev isort (xs : List α) := List.insertionSort (· ≤ ·) xs

theorem insort_nil (x : α) : insort x [] = [x] := rfl

theorem insort_cons (x y : α) (ys : List α) :
    insort x (y :: ys) = if x ≤ y then x :: y :: ys else y :: insort x ys := rfl

theorem isort_nil : isort ([] : List α) = [] := rfl

theorem isort_cons (x : α) (xs : List α) :
    isort (x :: xs) = insort x (isort xs) := rfl

/-- (2.1) -/
theorem mset_insort (x : α) (xs : List α) :
    mset (insort x xs) = {x} + mset xs := by
  rw [Multiset.singleton_add]
  exact Multiset.coe_eq_coe.mpr (List.perm_orderedInsert (· ≤ ·) x xs)

/-- (2.2) -/
theorem mset_isort (xs : List α) : mset (isort xs) = mset xs :=
  Multiset.coe_eq_coe.mpr (List.perm_insertionSort (· ≤ ·) xs)

/-- (2.3) -/
theorem mem_insort (x y : α) (xs : List α) :
    y ∈ insort x xs ↔ y = x ∨ y ∈ xs := List.mem_orderedInsert _

/-- (2.4) -/
theorem sorted_insort (a : α) (xs : List α) : sorted (insort a xs) ↔ sorted xs :=
  ⟨List.Pairwise.sublist (List.sublist_orderedInsert a xs),
    List.Sorted.orderedInsert a xs⟩

/-- (2.5) -/
theorem sorted_isort (xs : List α) : sorted (isort xs) :=
  List.sorted_insertionSort (· ≤ ·) xs

theorem isSorting_isort : IsSorting (isort (α := α)) :=
  fun xs => ⟨mset_isort xs, sorted_isort xs⟩

def Tinsort (x : α) : List α → ℕ
  | [] => 1
  | y :: ys => (if x ≤ y then 0 else Tinsort x ys) + 1

def Tisort : List α → ℕ
  | [] => 1
  | x :: xs => Tisort xs + Tinsort x (isort xs) + 1

/-- (2.6) -/
theorem Tinsort_bound (x : α) (xs : List α) : Tinsort x xs ≤ xs.length + 1 := by
  induction xs with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [Tinsort, List.length_cons]
    split <;> omega

/-- (2.7) -/
theorem length_insort (x : α) (xs : List α) : (insort x xs).length = xs.length + 1 :=
  List.orderedInsert_length _ xs x

/-- (2.8) -/
theorem length_isort (xs : List α) : (isort xs).length = xs.length :=
  List.length_insertionSort _ xs

/-- Lemma 2.1. -/
theorem Tisort_bound (xs : List α) : Tisort xs ≤ (xs.length + 1)^2 := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := Tinsort_bound x (isort xs)
    rw [length_isort] at h
    rw [Tisort, List.length_cons]
    nlinarith

/-- Exercise 2.1. -/
theorem sorting_unique (f : List α → List α) (hf : IsSorting f) (xs : List α) :
    f xs = isort xs :=
  List.eq_of_perm_of_sorted
    (Multiset.coe_eq_coe.mp ((hf xs).1.trans (mset_isort xs).symm))
    (hf xs).2 (sorted_isort xs)

/-! ### Exercise 2.2. Both extrema, including global bounds -/

theorem Tinsort_one (a : α) (xs : List α) (h : ∀ b ∈ xs, a ≤ b) :
    Tinsort a xs = 1 := by
  cases xs with
  | nil => rfl
  | cons b bs => rw [Tinsort, if_pos (h b List.mem_cons_self)]

theorem Tinsort_full (a : α) (xs : List α) (h : ∀ b ∈ xs, b < a) :
    Tinsort a xs = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [Tinsort, if_neg (not_le.mpr (h b List.mem_cons_self)),
        ih (fun c hc => h c (List.mem_cons_of_mem _ hc)), List.length_cons]

theorem Tisort_min (xs : List α) : 2 * xs.length + 1 ≤ Tisort xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h : 0 < Tinsort x (isort xs) := by
      cases isort xs <;> rw [Tinsort] <;> omega
    rw [Tisort, List.length_cons]
    omega

theorem Tisort_sorted (xs : List α) (h : sorted xs) :
    Tisort xs = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hl, hs⟩ := (sorted_cons x xs).mp h
    rw [Tisort, List.length_cons, ih hs, Tinsort_one x (isort xs)
      (fun b hb => hl b ((List.mem_insertionSort _).mp hb))]
    omega

theorem Tisort_max (xs : List α) :
    Tisort xs ≤ (xs.length + 1) * (xs.length + 2) / 2 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := Tinsort_bound x (isort xs)
    rw [length_isort] at h
    rw [Tisort, List.length_cons]
    nlinarith

theorem Tisort_reverse_range (n : ℕ) :
    Tisort (List.range n).reverse = (n + 1) * (n + 2) / 2 := by
  symm
  apply Nat.div_eq_of_eq_mul_left (by decide : 0 < 2)
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        Tisort, Tinsort_full, length_isort, List.length_reverse, List.length_range]
    · nlinarith
    · intro b hb
      exact List.mem_range.mp (List.mem_reverse.mp ((List.mem_insertionSort _).mp hb))

/-! ## 2.3. Quicksort

The key-parameterized implementation also supplies a second stable algorithm
for the final exercise of §2.7. Ordinary quicksort is its identity-key instance.
-/

variable {β : Type*}

theorem mset_filter (p : β → Prop) [DecidablePred p] (xs : List β) :
    mset (xs.filter fun x => decide (p x)) = (mset xs).filter p :=
  (Multiset.filter_coe p xs).symm

theorem mset_filter_complements (p q : β → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ x, p x ↔ ¬ q x) (s : Multiset β) : s.filter p + s.filter q = s := by
  rw [Multiset.filter_congr (s := s) (q := fun x => ¬q x) (fun x _ => h x),
      add_comm, Multiset.filter_add_not]

theorem sorted_append (xs ys : List α) :
    sorted (xs ++ ys) ↔ sorted xs ∧ sorted ys ∧ ∀ x ∈ xs, ∀ y ∈ ys, x ≤ y :=
  List.pairwise_append

theorem partition_perm (f : β → α) (x : β) (xs : List β) :
    ((xs.filter fun y => decide (f y < f x)) ++
      (xs.filter fun y => decide (f x ≤ f y))).Perm xs := by
  simpa only [← decide_not, not_lt] using List.filter_append_perm
    (fun y => decide (f y < f x)) xs

set_option wf.preprocess false in
def quicksort_key (f : β → α) : List β → List β
  | [] => []
  | x :: xs =>
    quicksort_key f (xs.filter fun y => decide (f y < f x)) ++
    x :: quicksort_key f (xs.filter fun y => decide (f x ≤ f y))
termination_by xs => xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem perm_quicksort_key (f : β → α) (xs : List β) : (quicksort_key f xs).Perm xs := by
  induction xs using quicksort_key.induct f with
  | case1 => rw [quicksort_key]
  | case2 x xs hl hr =>
    rw [quicksort_key]
    exact (hl.append (hr.cons x)).trans (List.perm_middle.trans ((partition_perm f x xs).cons x))

theorem sorted_quicksort_key (f : β → α) (xs : List β) :
    sorted ((quicksort_key f xs).map f) := by
  change List.Pairwise (· ≤ ·) _
  rw [List.pairwise_map]
  induction xs using quicksort_key.induct f with
  | case1 => rw [quicksort_key]; exact .nil
  | case2 x xs hl hr =>
    rw [quicksort_key, List.pairwise_append, List.pairwise_cons]
    have right : ∀ z ∈ quicksort_key f (xs.filter fun y => decide (f x ≤ f y)), f x ≤ f z :=
      fun z hz => of_decide_eq_true
        (List.mem_filter.mp ((perm_quicksort_key f _).mem_iff.mp hz)).2
    refine ⟨hl, ⟨right, hr⟩, ?_⟩
    intro y hy z hz
    have yl : f y < f x := of_decide_eq_true
      (List.mem_filter.mp ((perm_quicksort_key f _).mem_iff.mp hy)).2
    rcases List.mem_cons.mp hz with rfl | hz
    · exact yl.le
    · exact yl.le.trans (right z hz)

abbrev quicksort (xs : List α) : List α := quicksort_key id xs

theorem quicksort_cons (x : α) (xs : List α) :
    quicksort (x :: xs) = quicksort (xs.filter (· < x)) ++
      [x] ++ quicksort (xs.filter (x ≤ ·)) := by
  unfold quicksort
  rw [quicksort_key, List.append_assoc]
  rfl

/-- (2.9) -/
theorem mset_quicksort (xs : List α) : mset (quicksort xs) = mset xs :=
  Multiset.coe_eq_coe.mpr (perm_quicksort_key id xs)

theorem mem_quicksort (a : α) (xs : List α) : a ∈ quicksort xs ↔ a ∈ xs :=
  (perm_quicksort_key id xs).mem_iff

theorem sorted_quicksort (xs : List α) : sorted (quicksort xs) := by
  simpa only [List.map_id] using sorted_quicksort_key id xs

theorem isSorting_quicksort : IsSorting (quicksort (α := α)) :=
  fun xs => ⟨mset_quicksort xs, sorted_quicksort xs⟩

/-! Exercise 2.3. Only cons is used to accumulate the sorted output. -/
set_option wf.preprocess false in
def quicksort2 : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => quicksort2 (xs.filter (· < x))
      (x :: quicksort2 (xs.filter (x ≤ ·)) ys)
termination_by xs _ => xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem quicksort2_eq (xs ys : List α) : quicksort2 xs ys = quicksort xs ++ ys := by
  induction xs, ys using quicksort2.induct with
  | case1 ys => rw [quicksort2, quicksort, quicksort_key, List.nil_append]
  | case2 x xs ys hr hl =>
    rw [quicksort2, quicksort_cons, hl, hr]
    simp only [List.append_assoc, List.nil_append, List.cons_append]

/-! ### Exercise 2.4. Three-way partitioning -/

def partition3 (x : α) (xs : List α) : List α × List α × List α :=
  (xs.filter (· < x), xs.filter (· = x), xs.filter (x < ·))

theorem partition3_perm (x : α) (xs : List α) :
    (xs.filter (· < x) ++ (xs.filter (· = x) ++ xs.filter (x < ·))).Perm xs := by
  have he : (xs.filter (x ≤ ·)).filter (· = x) = xs.filter (· = x) := by
    rw [List.filter_filter]
    congr 1
    funext y
    by_cases h : y = x <;> simp [h]
  have hg : (xs.filter (x ≤ ·)).filter (fun y => !decide (y = x)) =
      xs.filter (x < ·) := by
    rw [List.filter_filter]
    congr 1
    funext y
    rcases lt_trichotomy y x with h | h | h
    · simp [not_le.mpr h, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.le, h.ne']
  have hp := List.filter_append_perm (fun y => decide (y = x)) (xs.filter (x ≤ ·))
  rw [he, hg] at hp
  exact ((List.Perm.refl _).append hp).trans (partition_perm id x xs)

set_option wf.preprocess false in
def quicksort3 : List α → List α
  | [] => []
  | x :: xs =>
    let parts := partition3 x xs
    quicksort3 parts.1 ++ x :: (parts.2.1 ++ quicksort3 parts.2.2)
termination_by xs => xs.length
decreasing_by
  all_goals
    simp only [partition3]
    exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem quicksort3_correct (xs : List α) :
    (quicksort3 xs).Perm xs ∧ sorted (quicksort3 xs) := by
  induction xs using quicksort3.induct with
  | case1 => rw [quicksort3]; exact ⟨.refl _, sorted_nil⟩
  | case2 x xs parts hl hg =>
    simp only [parts, partition3] at hl hg
    rw [quicksort3]
    simp only [partition3]
    constructor
    · exact (hl.1.append (((List.Perm.refl _).append hg.1).cons x)).trans
        (List.perm_middle.trans ((partition3_perm x xs).cons x))
    · have eq : ∀ a ∈ xs.filter (· = x), a = x :=
        fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
      have gt : ∀ a ∈ quicksort3 (xs.filter (x < ·)), x < a :=
        fun _ h => of_decide_eq_true (List.mem_filter.mp (hg.1.mem_iff.mp h)).2
      have ge : ∀ a ∈ xs.filter (· = x) ++ quicksort3 (xs.filter (x < ·)), x ≤ a := by
        intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact (eq a h).ge
        · exact (gt a h).le
      rw [sorted_append, sorted_cons, sorted_append]
      refine ⟨hl.2, ⟨ge, ⟨?_, hg.2, ?_⟩⟩, ?_⟩
      · have : xs.filter (· = x) = List.replicate (xs.filter (· = x)).length x :=
          List.eq_replicate_iff.mpr ⟨rfl, eq⟩
        rw [this]
        simp [sorted]
      · intro a ha b hb
        rw [eq a ha]
        exact (gt b hb).le
      · intro a ha b hb
        have hax : a < x := of_decide_eq_true (List.mem_filter.mp (hl.1.mem_iff.mp ha)).2
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hax.le
        · exact hax.le.trans (ge b hb)

theorem isSorting_quicksort3 : IsSorting (quicksort3 (α := α)) :=
  fun xs => ⟨Multiset.coe_eq_coe.mpr (quicksort3_correct xs).1, (quicksort3_correct xs).2⟩

/-! ### Exercise 2.5. Worst-case cost for the specified pivot and time function -/

def Tfilter (tp : β → ℕ) : List β → ℕ
  | [] => 1
  | x :: xs => tp x + Tfilter tp xs + 1

theorem Tfilter_unit (xs : List β) : Tfilter (fun _ => 1) xs = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [Tfilter, ih, List.length_cons]; omega

set_option wf.preprocess false in
def Tquicksort : List α → ℕ
  | [] => 1
  | x :: xs => Tquicksort (xs.filter (· < x)) + Tquicksort (xs.filter (x ≤ ·)) +
      2 * Tfilter (fun _ => 1) xs + 1
termination_by xs => xs.length
decreasing_by all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Tquicksort_sorted (xs : List α) (h : sorted xs) :
    Tquicksort xs = 2 * xs.length ^ 2 + 2 * xs.length + 1 := by
  induction xs with
  | nil => rw [Tquicksort]; rfl
  | cons x xs ih =>
    obtain ⟨hl, hs⟩ := (sorted_cons x xs).mp h
    have low : xs.filter (· < x) = [] :=
      List.filter_eq_nil_iff.mpr fun y hy => by simp [not_lt.mpr (hl y hy)]
    have high : xs.filter (x ≤ ·) = xs :=
      List.filter_eq_self.mpr fun y hy => decide_eq_true (hl y hy)
    rw [Tquicksort, low, high, Tquicksort, ih hs, Tfilter_unit, List.length_cons]
    ring

theorem Tquicksort_bound (xs : List α) :
    Tquicksort xs ≤ 2 * xs.length ^ 2 + 2 * xs.length + 1 := by
  induction xs using Tquicksort.induct with
  | case1 => rw [Tquicksort]; exact le_rfl
  | case2 x xs hl hr =>
    have hlen : (xs.filter (· < x)).length + (xs.filter (x ≤ ·)).length = xs.length := by
      rw [← List.length_append]
      exact (partition_perm id x xs).length_eq
    rw [Tquicksort, Tfilter_unit, List.length_cons, ← hlen]
    nlinarith [Nat.zero_le ((xs.filter (· < x)).length * (xs.filter (x ≤ ·)).length)]

/-! ## 2.7. Stability

The payload type is arbitrary. Only the keys carry a linear order.
-/

abbrev insort_key (f : β → α) (x : β) (xs : List β) :=
  List.orderedInsert (fun a b => f a ≤ f b) x xs

abbrev isort_key (f : β → α) (xs : List β) :=
  List.insertionSort (fun a b => f a ≤ f b) xs

theorem mset_isort_key (f : β → α) (xs : List β) : mset (isort_key f xs) = mset xs :=
  Multiset.coe_eq_coe.mpr (List.perm_insertionSort _ _)

/-- (2.32) -/
theorem sorted_isort_key (f : β → α) (xs : List β) :
    sorted ((isort_key f xs).map f) := by
  unfold isort_key
  rw [List.map_insertionSort _ (· ≤ ·) f xs (fun _ _ _ _ => Iff.rfl)]
  exact sorted_isort _

/-- (2.33) -/
theorem insort_key_front (f : β → α) (a : β) (xs : List β)
    (h : ∀ x ∈ xs, f a ≤ f x) : insort_key f a xs = a :: xs := by
  cases xs with
  | nil => rfl
  | cons x xs => exact List.orderedInsert_of_le _ xs (h x List.mem_cons_self)

/-- (2.34) -/
theorem filter_insort_key_neg (f : β → α) (p : β → Bool) (x : β) (xs : List β)
    (hx : p x = false) : (insort_key f x xs).filter p = xs.filter p := by
  unfold insort_key
  induction xs with
  | nil => simp [hx]
  | cons y ys ih =>
    rw [List.orderedInsert]
    split <;> simp only [List.filter_cons, hx, Bool.false_eq_true, if_false, ih]

/-- (2.35) -/
theorem filter_insort_key_pos (f : β → α) (p : β → Bool) (x : β) (xs : List β)
    (hs : sorted (xs.map f)) (hx : p x = true) :
    (insort_key f x xs).filter p = insort_key f x (xs.filter p) := by
  induction xs with
  | nil => simp [insort_key, hx]
  | cons y ys ih =>
    rw [List.map_cons, sorted_cons] at hs
    by_cases h : f x ≤ f y
    · have hfront : ∀ z ∈ (y :: ys).filter p, f x ≤ f z := by
        intro z hz
        rcases List.mem_cons.mp (List.mem_filter.mp hz).1 with rfl | hz
        · exact h
        · exact h.trans (hs.1 _ (List.mem_map_of_mem hz))
      rw [insort_key_front f x _ hfront]
      unfold insort_key
      rw [List.orderedInsert, if_pos h, List.filter_cons, if_pos hx]
    · specialize ih hs.2
      unfold insort_key at *
      cases hp : p y <;> simp [h, hp, ih]

/-- Lemma 2.9. The subsequence of records with any fixed key is unchanged. -/
theorem isort_key_stable (f : β → α) (k : α) (xs : List β) :
    (isort_key f xs).filter (fun y => decide (f y = k)) =
      xs.filter (fun y => decide (f y = k)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    let p : β → Bool := fun y => decide (f y = k)
    change (insort_key f a (isort_key f xs)).filter p = (a :: xs).filter p
    rw [List.filter_cons]
    by_cases ha : f a = k
    · have hp : p a = true := decide_eq_true ha
      rw [if_pos hp, filter_insort_key_pos _ _ _ _ (sorted_isort_key f xs) hp, ih]
      exact insort_key_front _ _ _ (fun y hy => le_of_eq
        (ha.trans (of_decide_eq_true (List.mem_filter.mp hy).2).symm))
    · have hp : p a = false := decide_eq_false ha
      rw [filter_insort_key_neg _ _ _ _ hp, if_neg (by simp [hp])]
      exact ih

/-- The extension at the end of §2.7. Quicksort with stable filtering places
the pivot before equal keys in the right partition. -/
theorem quicksort_key_stable (f : β → α) (k : α) (xs : List β) :
    (quicksort_key f xs).filter (fun y => decide (f y = k)) =
      xs.filter (fun y => decide (f y = k)) := by
  induction xs using quicksort_key.induct f with
  | case1 => rw [quicksort_key]
  | case2 x xs hl hr =>
    let p : β → Bool := fun y => decide (f y = k)
    have low : (xs.filter (fun y => decide (f y < f x))).filter p =
        if k < f x then xs.filter p else [] := by
      rw [List.filter_filter]
      by_cases h : k < f x
      · rw [if_pos h]
        congr 1
        funext y
        by_cases hy : f y = k <;> simp [p, hy, h]
      · rw [if_neg h, List.filter_eq_nil_iff]
        intro y _
        by_cases hy : f y = k <;> simp [p, hy, h]
    have high : (xs.filter (fun y => decide (f x ≤ f y))).filter p =
        if f x ≤ k then xs.filter p else [] := by
      rw [List.filter_filter]
      by_cases h : f x ≤ k
      · rw [if_pos h]
        congr 1
        funext y
        by_cases hy : f y = k <;> simp [p, hy, h]
      · rw [if_neg h, List.filter_eq_nil_iff]
        intro y _
        by_cases hy : f y = k <;> simp [p, hy, h]
    rw [quicksort_key, List.filter_append, List.filter_cons, hl, hr, low, high]
    by_cases h : k < f x
    · simp [p, h, h.ne', not_le.mpr h]
    · simp [p, h, le_of_not_gt h, List.filter_cons]

end FunctionalAlgorithms.Sorting

namespace FunctionalAlgorithms.Sorting
variable {α : Type*} [LinearOrder α]

/-! ## 2.4 Top-down merge sort -/

/-- The library's merge chooses the left head on ties. -/
def merge (xs ys : List α) := List.merge xs ys (fun x y => decide (x ≤ y))

/-- (2.13) -/
theorem length_merge (xs ys : List α) :
    (merge xs ys).length = xs.length + ys.length :=
  List.length_merge _ _ _

def Cmerge : List α → List α → ℕ
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys =>
    1 + if x ≤ y then Cmerge xs (y :: ys) else Cmerge (x :: xs) ys
termination_by xs ys => xs.length + ys.length
decreasing_by all_goals simp

/-- (2.15) -/
theorem Cmerge_bound (xs ys : List α) :
    Cmerge xs ys ≤ xs.length + ys.length := by
  induction xs, ys using Cmerge.induct <;> rw [Cmerge]
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · simp only [List.length_cons] at *
    split <;> omega

theorem merge_cons_cons (x y : α) (xs ys : List α) :
    merge (x :: xs) (y :: ys) =
      if x ≤ y then x :: merge xs (y :: ys) else y :: merge (x :: xs) ys := by
  simp only [merge, List.cons_merge_cons, decide_eq_true_eq]

/-- (2.10) -/
theorem mset_merge (xs ys : List α) : mset (merge xs ys) = mset xs + mset ys := by
  exact Multiset.coe_eq_coe.mpr (List.merge_perm_append _)

/-- Membership form of (2.11). -/
theorem mem_merge {x : α} {xs ys : List α} :
    x ∈ merge xs ys ↔ x ∈ xs ∨ x ∈ ys := List.mem_merge

/-- (2.12). The converse matters since the merge keeps the order
of both inputs even if one of them is unsorted. -/
theorem sorted_merge (xs ys : List α) :
    sorted (merge xs ys) ↔ sorted xs ∧ sorted ys := by
  refine ⟨?_, fun ⟨hx, hy⟩ => List.Sorted.merge (r := (· ≤ ·)) hx hy⟩
  induction xs, ys using Cmerge.induct with
  | case1 => simp [merge, sorted]
  | case2 => simp [merge, sorted]
  | case3 x xs y ys ih₁ ih₂ =>
    rw [merge_cons_cons]
    split <;> intro h
    · obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
      exact ⟨List.pairwise_cons.mpr ⟨fun z hz => head z (mem_merge.mpr (.inl hz)),
        (ih₁ tail).1⟩, (ih₁ tail).2⟩
    · obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
      exact ⟨(ih₂ tail).1, List.pairwise_cons.mpr ⟨fun z hz => head z (mem_merge.mpr (.inr hz)),
        (ih₂ tail).2⟩⟩

def msort (xs : List α) : List α :=
  if xs.length ≤ 1 then xs
  else merge (msort (xs.take (xs.length / 2))) (msort (xs.drop (xs.length / 2)))
termination_by xs.length
decreasing_by all_goals simp; omega

private theorem sorted_short (xs : List α) (h : xs.length ≤ 1) : sorted xs := by
  match xs with
  | [] | [_] => simp [sorted]
  | _ :: _ :: _ => simp at h

/-- Lemma 2.2. -/
theorem mset_msort (xs : List α) : mset (msort xs) = mset xs := by
  induction xs using msort.induct with
  | case1 xs h => rw [msort, if_pos h]
  | case2 xs h ih₁ ih₂ =>
    rw [msort, if_neg h, mset_merge, ih₁, ih₂]
    simp only [mset, Multiset.coe_add, List.take_append_drop]

/-- Lemma 2.3. -/
theorem sorted_msort (xs : List α) : sorted (msort xs) := by
  induction xs using msort.induct with
  | case1 xs h => rw [msort, if_pos h]; exact sorted_short xs h
  | case2 xs h ih₁ ih₂ => rw [msort, if_neg h, sorted_merge]; exact ⟨ih₁, ih₂⟩

/-- (2.14) -/
theorem length_msort (xs : List α) : (msort xs).length = xs.length :=
  (Multiset.coe_eq_coe.mp (mset_msort xs)).length_eq

def Cmsort (xs : List α) : ℕ :=
  if xs.length ≤ 1 then 0
  else
    let l := xs.take (xs.length / 2)
    let r := xs.drop (xs.length / 2)
    Cmsort l + Cmsort r + Cmerge (msort l) (msort r)
termination_by xs.length
decreasing_by all_goals simp; omega

/-- Lemma 2.4. -/
theorem Cmsort_bound (xs : List α) (k : ℕ) (n : xs.length = 2 ^ k) :
    Cmsort xs ≤ k * 2 ^ k := by
  induction k generalizing xs with
  | zero => rw [Cmsort, if_pos (by simpa using n.le)]; exact Nat.zero_le _
  | succ k ih =>
    rw [Cmsort]
    split
    · exact Nat.zero_le _
    · let l := xs.take (xs.length / 2)
      let r := xs.drop (xs.length / 2)
      rw [pow_succ] at n ⊢
      have hl : l.length = 2 ^ k := by simp only [l, List.length_take]; omega
      have hr : r.length = 2 ^ k := by simp only [r, List.length_drop]; omega
      have cmp := Cmerge_bound (msort l) (msort r)
      rw [length_msort, length_msort, hl, hr] at cmp
      exact (Nat.add_le_add (Nat.add_le_add (ih l hl) (ih r hr)) cmp).trans (by ring_nf; omega)

/-! ### Exercise 2.6. Distribute pairs to two accumulators in a single pass. -/

def halve {β : Type*} : List β → List β × List β → List β × List β
  | [], p => p
  | [x], (l, r) => (x :: l, r)
  | x :: y :: xs, (l, r) => halve xs (x :: l, y :: r)

theorem halve_example : halve [2,3,4] ([0],[1]) = ([4,2,0],[3,1]) := by rfl

theorem length_halve {β : Type*} (xs : List β) (p : List β × List β) :
    (halve xs p).1.length = (xs.length + 1) / 2 + p.1.length ∧
    (halve xs p).2.length = xs.length / 2 + p.2.length := by
  induction xs, p using halve.induct with
  | case1 | case2 => simp [halve, Nat.add_comm]
  | case3 x y xs l r ih =>
    simp only [halve, List.length_cons] at *
    omega

private theorem bag_head {β : Type*} (x : β) (xs : List β) :
    mset (x :: xs) = {x} + mset xs := rfl

private theorem bag_append {β : Type*} (xs ys : List β) :
    mset (xs ++ ys) = mset xs + mset ys := rfl

theorem mset_halve {β : Type*} (xs : List β) (p : List β × List β) :
    mset (halve xs p).1 + mset (halve xs p).2 = mset xs + mset p.1 + mset p.2 := by
  induction xs, p using halve.induct with
  | case1 | case2 => simp [halve, mset, Multiset.coe_add]
  | case3 x y xs l r ih =>
    rw [halve, ih]
    simp only [bag_head]
    ac_rfl

def msort2 : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: xs =>
    let p := halve (x :: y :: xs) ([], [])
    merge (msort2 p.1) (msort2 p.2)
termination_by xs => xs.length
decreasing_by
  all_goals
    have h := length_halve (x :: y :: xs) ([], [])
    simp only [List.length_cons, List.length_nil] at h ⊢
    omega

theorem mset_msort2 (xs : List α) : mset (msort2 xs) = mset xs := by
  induction xs using msort2.induct with
  | case1 | case2 => rw [msort2]
  | case3 x y xs p ih₁ ih₂ =>
    rw [msort2]
    rw [mset_merge, ih₁, ih₂]
    unfold p
    rw [mset_halve]
    simp [mset]

theorem sorted_msort2 (xs : List α) : sorted (msort2 xs) := by
  induction xs using msort2.induct with
  | case1 | case2 => simp [msort2, sorted]
  | case3 x y xs p ih₁ ih₂ =>
    rw [msort2]
    exact (sorted_merge _ _).mpr ⟨ih₁, ih₂⟩

/-! ## 2.5 Bottom-up merge sort -/

def merge_adj : List (List α) → List (List α)
  | [] => []
  | [xs] => [xs]
  | xs :: ys :: zss => merge xs ys :: merge_adj zss

/-- (2.16) -/
theorem length_merge_adj (xss : List (List α)) :
    (merge_adj xss).length = (xss.length + 1) / 2 := by
  induction xss using merge_adj.induct <;> simp [merge_adj, *]
  omega

def merge_all : List (List α) → List α
  | [] => []
  | [xs] => xs
  | xs :: ys :: zss => merge_all (merge_adj (xs :: ys :: zss))
termination_by xss => xss.length
decreasing_by rw [length_merge_adj]; simp; omega

def msort_bu (xs : List α) := merge_all (xs.map (fun x => [x]))

private theorem bag_row {β : Type*} (xs : List β) (xss : List (List β)) :
    mset_mset (xs :: xss) = mset xs + mset_mset xss := rfl

/-- Flattening gives exactly the chapter's sum of multisets. -/
theorem mset_mset_sum {β : Type*} (xss : List (List β)) :
    mset_mset xss = ((mset xss).map mset).sum := by
  induction xss with
  | nil => simp [mset_mset, mset]
  | cons xs xss ih =>
    rw [bag_row, ih, bag_head, Multiset.singleton_add]
    simp

theorem mset_merge_adj (xss : List (List α)) :
    mset_mset (merge_adj xss) = mset_mset xss := by
  induction xss using merge_adj.induct with
  | case1 | case2 => rfl
  | case3 xs ys zss ih =>
    rw [merge_adj, bag_row, mset_merge, ih, bag_row, bag_row, add_assoc]

/-- (2.17) -/
theorem mset_merge_all (xss : List (List α)) :
    mset (merge_all xss) = mset_mset xss := by
  induction xss using merge_all.induct with
  | case1 | case2 => simp [merge_all, mset_mset]
  | case3 xs ys zss ih => rw [merge_all, ih, mset_merge_adj]

theorem mset_msort_bu (xs : List α) : mset (msort_bu xs) = mset xs := by
  rw [msort_bu, mset_merge_all]
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, bag_row, ih]; rfl

theorem sorted_merge_adj (xss : List (List α)) (h : ∀ xs ∈ xss, sorted xs) :
    ∀ xs ∈ merge_adj xss, sorted xs := by
  induction xss using merge_adj.induct with
  | case1 | case2 => exact h
  | case3 xs ys zss ih =>
    simp only [List.forall_mem_cons] at h
    rw [merge_adj, List.forall_mem_cons]
    exact ⟨(sorted_merge _ _).mpr ⟨h.1, h.2.1⟩, ih h.2.2⟩

/-- (2.18) -/
theorem sorted_merge_all (xss : List (List α)) (h : ∀ xs ∈ xss, sorted xs) :
    sorted (merge_all xss) := by
  induction xss using merge_all.induct with
  | case1 => simp [merge_all, sorted]
  | case2 xs => rw [merge_all]; exact h xs (by simp)
  | case3 xs ys zss ih => rw [merge_all]; exact ih (sorted_merge_adj _ h)

theorem sorted_msort_bu (xs : List α) : sorted (msort_bu xs) := by
  apply sorted_merge_all
  simp [sorted]

/-! ### 2.5.2 Comparison counts -/

def Cmerge_adj : List (List α) → ℕ
  | [] => 0
  | [_] => 0
  | xs :: ys :: zss => Cmerge xs ys + Cmerge_adj zss

def Cmerge_all : List (List α) → ℕ
  | [] => 0
  | [_] => 0
  | xs :: ys :: zss =>
      Cmerge_adj (xs :: ys :: zss) + Cmerge_all (merge_adj (xs :: ys :: zss))
termination_by xss => xss.length
decreasing_by rw [length_merge_adj]; simp; omega

def Cmsort_bu (xs : List α) := Cmerge_all (xs.map (fun x => [x]))

/-- (2.19) -/
theorem uniform_merge_adj (xss : List (List α)) (m : ℕ) (he : Even xss.length)
    (hu : ∀ xs ∈ xss, xs.length = m) : ∀ xs ∈ merge_adj xss, xs.length = 2 * m := by
  induction xss using merge_adj.induct with
  | case1 => simp [merge_adj]
  | case2 xs => simp [Nat.even_iff] at he
  | case3 xs ys zss ih =>
    simp only [List.forall_mem_cons] at hu
    rw [merge_adj, List.forall_mem_cons, length_merge, hu.1, hu.2.1]
    refine ⟨by omega, ih ?_ hu.2.2⟩
    simp only [Nat.even_iff, List.length_cons] at he ⊢
    omega

/-- (2.20) -/
theorem Cmerge_adj_uniform (xss : List (List α)) (m : ℕ)
    (hu : ∀ xs ∈ xss, xs.length = m) : Cmerge_adj xss ≤ m * xss.length := by
  induction xss using merge_adj.induct with
  | case1 | case2 => simp [Cmerge_adj]
  | case3 xs ys zss ih =>
    simp only [List.forall_mem_cons] at hu
    have hc := Cmerge_bound xs ys
    rw [hu.1, hu.2.1] at hc
    rw [Cmerge_adj, List.length_cons, List.length_cons, Nat.mul_succ, Nat.mul_succ]
    have := ih hu.2.2
    omega

/-- Lemma 2.5. -/
theorem Cmerge_all_uniform (xss : List (List α)) (m k : ℕ)
    (hu : ∀ xs ∈ xss, xs.length = m) (hn : xss.length = 2 ^ k) :
    Cmerge_all xss ≤ m * k * 2 ^ k := by
  induction k generalizing xss m with
  | zero =>
    match xss with
    | [] | [_] => simp [Cmerge_all]
    | _ :: _ :: _ => simp at hn
  | succ k ih =>
    rw [pow_succ] at hn ⊢
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    have step : Cmerge_all xss = Cmerge_adj xss + Cmerge_all (merge_adj xss) := by
      match xss with
      | [] | [_] => simp only [List.length_cons, List.length_nil] at hn; omega
      | _ :: _ :: _ => rw [Cmerge_all]
    have he : Even xss.length := Nat.even_iff.mpr (by omega)
    have hl : (merge_adj xss).length = 2 ^ k := by rw [length_merge_adj, hn]; omega
    have h₁ := Cmerge_adj_uniform xss m hu
    rw [hn] at h₁
    have h₂ := ih _ _ (uniform_merge_adj xss m he hu) hl
    rw [step]
    exact (Nat.add_le_add h₁ h₂).trans (by ring_nf; omega)

/-- Corollary 2.6. -/
theorem Cmsort_bu_bound (xs : List α) (k : ℕ) (h : xs.length = 2 ^ k) :
    Cmsort_bu xs ≤ k * 2 ^ k := by
  simpa only [one_mul] using
    Cmerge_all_uniform (xs.map (fun x => [x])) 1 k (by simp) (by simpa)

/-! ## 2.6 Natural merge sort -/

mutual
  def runs : List α → List (List α)
    | [] => []
    | [a] => [[a]]
    | a :: b :: xs =>
      if b < a then desc b [a] xs else asc b (List.cons a) xs
  termination_by xs => (xs.length, 0)
  decreasing_by all_goals simp_wf; omega

  def asc (a : α) (f : List α → List α) : List α → List (List α)
    | [] => [f [a]]
    | b :: bs =>
      if ¬ b < a then asc b (f ∘ List.cons a) bs else f [a] :: runs (b :: bs)
  termination_by xs => (xs.length, 1)
  decreasing_by all_goals simp_wf; omega

  def desc (a : α) (as : List α) : List α → List (List α)
    | [] => [a :: as]
    | b :: bs =>
      if b < a then desc b (a :: as) bs else (a :: as) :: runs (b :: bs)
  termination_by xs => (xs.length, 1)
  decreasing_by all_goals simp_wf; omega
end

def nmsort (xs : List α) := merge_all (runs xs)

/-- Difference-list invariant from (2.21). -/
def IsDiffList {β : Type*} (f : List β → List β) : Prop :=
  ∀ xs ys, f (xs ++ ys) = f xs ++ ys

private theorem bag_diff {β : Type*} {f : List β → List β} (h : IsDiffList f) (a : β) :
    mset (f [a]) = mset (f []) + {a} := by
  have ha : f [a] = f [] ++ [a] := h [] [a]
  rw [ha, bag_append]
  rfl

private theorem run_bags :
    (∀ xs : List α, mset_mset (runs xs) = mset xs) ∧
    (∀ (a : α) f ys, IsDiffList f →
      mset_mset (asc a f ys) = {a} + mset (f []) + mset ys) ∧
    (∀ (a : α) as ys, mset_mset (desc a as ys) = {a} + mset as + mset ys) := by
  apply runs.mutual_induct
  · rw [runs]; rfl
  · intro a
    rw [runs]; rfl
  · intro a b xs h ih
    rw [runs, if_pos h, ih, bag_head a (b :: xs), bag_head b]
    change {b} + ({a} : Multiset α) + mset xs = _
    ac_rfl
  · intro a b xs h ih
    rw [runs, if_neg h, ih (by intro l r; rfl), bag_head a (b :: xs), bag_head b]
    change {b} + ({a} : Multiset α) + mset xs = _
    ac_rfl
  · intro a f hf
    rw [asc, bag_row, bag_diff hf, add_comm _ ({a} : Multiset α)]
    rfl
  · intro a f b bs h ih hf
    have hg : IsDiffList (f ∘ List.cons a) := fun xs ys => hf (a :: xs) ys
    rw [asc, if_pos h, ih hg, Function.comp_apply, bag_diff hf, bag_head]
    ac_rfl
  · intro a f b bs h ih hf
    rw [asc, if_neg h, bag_row, ih, bag_diff hf, add_comm _ ({a} : Multiset α)]
  · intro a as
    rw [desc, bag_row, bag_head]
    rfl
  · intro a as b bs h ih
    rw [desc, if_pos h, ih, bag_head, bag_head]
    ac_rfl
  · intro a as b bs h ih
    rw [desc, if_neg h, bag_row, ih, bag_head]

/-- (2.21) -/
theorem mset_asc (a : α) (f : List α → List α) (ys : List α) (hf : IsDiffList f) :
    mset_mset (asc a f ys) = {a} + mset (f []) + mset ys :=
  run_bags.2.1 a f ys hf

/-- (2.22) -/
theorem mset_desc (a : α) (as ys : List α) :
    mset_mset (desc a as ys) = {a} + mset as + mset ys :=
  run_bags.2.2 a as ys

/-- (2.23) -/
theorem mset_runs (xs : List α) : mset_mset (runs xs) = mset xs := run_bags.1 xs

/-- (2.24) -/
theorem mset_nmsort (xs : List α) : mset (nmsort xs) = mset xs := by
  rw [nmsort, mset_merge_all, mset_runs]

private theorem sorted_prepend {a b : α} {xs : List α}
    (h : a ≤ b) (hs : sorted (b :: xs)) : sorted (a :: b :: xs) := by
  refine List.pairwise_cons.mpr ⟨?_, hs⟩
  rw [List.forall_mem_cons]
  exact ⟨h, fun x hx => h.trans ((List.pairwise_cons.mp hs).1 x hx)⟩

/-- (2.25). The ascending accumulator preserves every sorted continuation
starting at its current head. The descending accumulator is already sorted. -/
theorem sorted_runs (xs : List α) : ∀ ys ∈ runs xs, sorted ys := by
  refine runs.induct (motive1 := fun xs : List α => ∀ ys ∈ runs xs, sorted ys)
    (motive2 := fun a f xs =>
      (∀ zs, sorted (a :: zs) → sorted (f (a :: zs))) → ∀ ys ∈ asc a f xs, sorted ys)
    (motive3 := fun a as xs => sorted (a :: as) → ∀ ys ∈ desc a as xs, sorted ys)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ xs
  · simp [runs, sorted]
  · intro a; simp [runs, sorted]
  · intro a b xs h ih
    simp only [runs, if_pos h]
    exact ih (sorted_prepend h.le (List.pairwise_singleton _ _))
  · intro a b xs h ih
    simp only [runs, if_neg h]
    exact ih (fun _ hs => sorted_prepend (le_of_not_gt h) hs)
  · intro a f hf
    simp only [asc, List.forall_mem_singleton]
    exact hf [] (List.pairwise_singleton _ _)
  · intro a f b bs h ih hf
    simp only [asc, if_pos h]
    exact ih (fun zs hz => hf (b :: zs) (sorted_prepend (le_of_not_gt h) hz))
  · intro a f b bs h ih hf
    simp only [asc, if_neg h, List.forall_mem_cons]
    exact ⟨hf [] (List.pairwise_singleton _ _), ih⟩
  · intro a as; simp [desc]
  · intro a as b bs h ih hs
    simp only [desc, if_pos h]
    exact ih (sorted_prepend h.le hs)
  · intro a as b bs h ih hs
    simp only [desc, if_neg h, List.forall_mem_cons]
    exact ⟨hs, ih⟩

/-- (2.26) -/
theorem sorted_nmsort (xs : List α) : sorted (nmsort xs) :=
  sorted_merge_all _ (sorted_runs xs)

end FunctionalAlgorithms.Sorting


namespace FunctionalAlgorithms.Sorting

variable {α : Type*} [LinearOrder α]

/-! ## 2.6.2 Comparison counts for natural merge sort -/

/-- (2.27) One pass charges at most one comparison per input element. -/
theorem Cmerge_adj_flatten (xss : List (List α)) :
    Cmerge_adj xss ≤ xss.flatten.length := by
  induction xss using merge_adj.induct with
  | case1 => simp [Cmerge_adj]
  | case2 => simp [Cmerge_adj]
  | case3 xs ys zss ih =>
    simp only [Cmerge_adj, List.flatten_cons, List.length_append]
    have := Cmerge_bound xs ys
    omega

/-- (2.28) -/
theorem length_flatten_merge_adj (xss : List (List α)) :
    (merge_adj xss).flatten.length = xss.flatten.length := by
  exact (Multiset.coe_eq_coe.mp (mset_merge_adj xss)).length_eq

/-- (2.29) -/
theorem clog_step (n : ℕ) (h : 2 ≤ n) :
    Nat.clog 2 n = Nat.clog 2 ((n - 1) / 2 + 1) + 1 := by
  rw [Nat.clog_of_two_le (by decide : 1 < 2) h]
  congr 2
  omega

/-- Lemma 2.7. The number of runs need not be a power of two. -/
theorem Cmerge_all_bound (xss : List (List α)) :
    Cmerge_all xss ≤ xss.flatten.length * Nat.clog 2 xss.length := by
  induction xss using Cmerge_all.induct with
  | case1 => simp [Cmerge_all]
  | case2 => simp [Cmerge_all]
  | case3 xs ys zss ih =>
    let rows := xs :: ys :: zss
    have hc : Nat.clog 2 rows.length = Nat.clog 2 (merge_adj rows).length + 1 := by
      rw [clog_step _ (by simp [rows]), length_merge_adj]
      congr 2
      simp only [rows, List.length_cons]
      omega
    rw [Cmerge_all, hc, Nat.mul_add, Nat.mul_one, add_comm _ rows.flatten.length]
    rw [length_flatten_merge_adj] at ih
    exact Nat.add_le_add (Cmerge_adj_flatten rows) ih

mutual
  def Cruns : List α → ℕ
    | [] | [_] => 0
    | a :: b :: xs => 1 + if b < a then Cdesc b xs else Casc b xs
  termination_by xs => (xs.length, 0)
  decreasing_by all_goals simp_wf; omega

  def Casc (a : α) : List α → ℕ
    | [] => 0
    | b :: bs => 1 + if ¬ b < a then Casc b bs else Cruns (b :: bs)
  termination_by xs => (xs.length, 1)
  decreasing_by all_goals simp_wf; omega

  def Cdesc (a : α) : List α → ℕ
    | [] => 0
    | b :: bs => 1 + if b < a then Cdesc b bs else Cruns (b :: bs)
  termination_by xs => (xs.length, 1)
  decreasing_by all_goals simp_wf; omega
end

def Cnmsort (xs : List α) := Cruns xs + Cmerge_all (runs xs)

/-- (2.30) The run count bound is independent of the accumulator. -/
theorem run_lengths :
    (∀ xs : List α, (runs xs).length ≤ xs.length) ∧
    (∀ (a : α) f ys, (asc a f ys).length ≤ 1 + ys.length) ∧
    (∀ (a : α) as ys, (desc a as ys).length ≤ 1 + ys.length) := by
  apply runs.mutual_induct
  · rw [runs]; simp
  · intro a; rw [runs]; simp
  · intro a b xs h ih; rw [runs, if_pos h]; simp only [List.length_cons]; omega
  · intro a b xs h ih; rw [runs, if_neg h]; simp only [List.length_cons]; omega
  · intro a f; rw [asc]; simp
  · intro a f b bs h ih; rw [asc, if_pos h]; simp only [List.length_cons]; omega
  · intro a f b bs h ih; rw [asc, if_neg h]; simp only [List.length_cons] at *; omega
  · intro a as; rw [desc]; simp
  · intro a as b bs h ih; rw [desc, if_pos h]; simp only [List.length_cons]; omega
  · intro a as b bs h ih; rw [desc, if_neg h]; simp only [List.length_cons] at *; omega

/-- (2.31) with equality. Each adjacent pair is compared once. -/
theorem run_comparisons :
    (∀ xs : List α, Cruns xs = xs.length - 1) ∧
    (∀ (a : α) ys, Casc a ys = ys.length) ∧
    (∀ (a : α) ys, Cdesc a ys = ys.length) := by
  apply Cruns.mutual_induct
  · rw [Cruns]; rfl
  · intro a; rw [Cruns]; rfl
  · intro a b xs hl hr; rw [Cruns, hl, hr, ite_self]; simp only [List.length_cons]; omega
  · intro a; rw [Casc]; rfl
  · intro a b bs hl hr; rw [Casc, hl, hr]; simp only [List.length_cons, Nat.add_sub_cancel, ite_self]; omega
  · intro a; rw [Cdesc]; rfl
  · intro a b bs hl hr; rw [Cdesc, hl, hr]; simp only [List.length_cons, Nat.add_sub_cancel, ite_self]; omega

/-- Lemma 2.8. -/
theorem Cnmsort_bound (xs : List α) :
    Cnmsort xs ≤ xs.length + xs.length * Nat.clog 2 xs.length := by
  have he := (Multiset.coe_eq_coe.mp (mset_runs xs)).length_eq
  have hm := Cmerge_all_bound (runs xs)
  rw [he] at hm
  rw [Cnmsort, run_comparisons.1]
  exact Nat.add_le_add (Nat.sub_le _ _) (hm.trans
    (Nat.mul_le_mul_left _ (Nat.clog_mono_right 2 (run_lengths.1 xs))))

end FunctionalAlgorithms.Sorting
