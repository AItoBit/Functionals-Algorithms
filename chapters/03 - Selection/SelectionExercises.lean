import Selection

/-!
# Chapter 3 exercises

The cutoff and general group-size results (3.6 and 3.8) are in Selection.
-/

namespace FunctionalAlgorithms.Selection
open FunctionalAlgorithms.Sorting

variable {α : Type*} [LinearOrder α]

/-! ## 3.1–3.3. A one-pass algorithm for a fixed rank -/

/-- The outer loop is tail recursive. Each step retains at most `m` keys. -/
def takeLoop (m : ℕ) (acc : List α) : List α → List α
  | [] => acc
  | x :: xs => takeLoop m ((insort x acc).take m) xs

def take_sort (m : ℕ) (xs : List α) : List α := takeLoop m [] xs

private theorem truncate_insert (m : ℕ) (x : α) (xs : List α) :
    (insort x (xs.take m)).take m = (insort x xs).take m := by
  induction m generalizing xs with
  | zero => simp
  | succ m ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      rw [List.take_succ_cons, insort_cons, insort_cons]
      split
      · cases m <;> simp [List.take_take]
      · simp only [List.take_succ_cons, ih]

theorem takeLoop_invariant (m : ℕ) (xs acc : List α) :
    takeLoop m ((isort acc).take m) xs = (isort (xs ++ acc)).take m := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rw [takeLoop, truncate_insert, ← isort_cons, ih, List.cons_append,
      sort_perm (List.perm_middle (a := x) (l₁ := xs) (l₂ := acc))]

theorem take_sort_eq (m : ℕ) (xs : List α) :
    take_sort m xs = (isort xs).take m := by
  simpa [take_sort, isort_nil] using takeLoop_invariant m xs []

variable [Inhabited α]

def select_fixed (k : ℕ) (xs : List α) : α := (take_sort (k+1) xs)[k]?.getD default

theorem select_fixed_eq (k : ℕ) (xs : List α) : select_fixed k xs = select k xs := by
  simp [select_fixed, take_sort_eq, select]

/-- A minimum scan. The library function min? folds min from the head. -/
def select0 (xs : List α) : α := xs.min?.getD default

def greatest (xs : List α) : α := xs.max?.getD default

theorem minimum_spec {xs : List α} (h : xs ≠ []) :
    select0 xs ∈ xs ∧ ∀ y ∈ xs, select0 xs ≤ y := by
  letI : Std.LawfulOrderMin α := { min_eq_or := min_choice, le_min_iff := fun _ _ _ => le_min_iff }
  cases he : xs.min? with
  | none => exact (h (List.min?_eq_none_iff.mp he)).elim
  | some a => simpa [select0, he] using List.min?_eq_some_iff.mp he

theorem greatest_spec {xs : List α} (h : xs ≠ []) :
    greatest xs ∈ xs ∧ ∀ y ∈ xs, y ≤ greatest xs := by
  letI : Std.LawfulOrderMax α := { max_eq_or := max_choice, max_le_iff := fun _ _ _ => max_le_iff }
  cases he : xs.max? with
  | none => exact (h (List.max?_eq_none_iff.mp he)).elim
  | some a => simpa [greatest, he] using List.max?_eq_some_iff.mp he

theorem select0_eq {xs : List α} (h : xs ≠ []) : select0 xs = select 0 xs := by
  have hk := List.length_pos_iff.mpr h
  have hm := minimum_spec h
  apply rank_unique hk _ (select_rank hk)
  constructor
  · rw [List.filter_eq_nil_iff.mpr (fun x hx hh =>
      (not_lt_of_ge (hm.2 x hx)) (of_decide_eq_true hh))]
    exact le_rfl
  · exact List.length_filter_lt_length_iff_exists.mpr ⟨_, hm.1, by simp⟩

/-- An accumulator containing the least two elements seen so far, counting ties. -/
def select1 (xs : List α) : α := (takeLoop 2 [] xs)[1]?.getD default

theorem select1_fixed (xs : List α) : select1 xs = select_fixed 1 xs := rfl

theorem select1_eq (xs : List α) : select1 xs = select 1 xs := select_fixed_eq 1 xs

/-- Canonical cost. Insertion uses its Chapter 2 count. Copying a prefix
costs one per copied cell plus one. The loop itself costs one per call. -/
def TtakeLoop (m : ℕ) (acc : List α) : List α → ℕ
  | [] => 1
  | x :: xs =>
    let next := (insort x acc).take m
    Tinsort x acc + (next.length + 1) + 1 + TtakeLoop m next xs

/-- The final index lookup costs up to k+1, and its enclosing call costs one. -/
def Tselect_fixed (k : ℕ) (xs : List α) : ℕ := TtakeLoop (k+1) [] xs + (k+1) + 1

omit [Inhabited α] in
theorem TtakeLoop_bound (m : ℕ) (xs acc : List α) (h : acc.length ≤ m) :
    TtakeLoop m acc xs ≤ (2*m+3)*xs.length + 1 := by
  induction xs generalizing acc with
  | nil => simp [TtakeLoop]
  | cons x xs ih =>
    have hi := Tinsort_bound x acc
    have hl := List.length_take_le m (insort x acc)
    specialize ih _ hl
    rw [TtakeLoop, List.length_cons, Nat.mul_succ]
    omega

omit [Inhabited α] in
theorem Tselect_fixed_bound (k : ℕ) (xs : List α) :
    Tselect_fixed k xs ≤ 2*k*xs.length + 5*xs.length + k + 3 := by
  have h := TtakeLoop_bound (k+1) xs [] (by simp)
  unfold Tselect_fixed
  nlinarith

/-! ## 3.4. Every position can affect the answer -/

theorem select_inj {xs : List α} {i j : ℕ} (h : xs.Nodup)
    (hi : i < xs.length) (hj : j < xs.length) :
    select i xs = select j xs ↔ i = j := by
  have hn : (isort xs).Nodup := (List.perm_insertionSort _ _).nodup_iff.mpr h
  rw [select_index hi, select_index hj]
  exact hn.getElem_inj_iff

/-- Two replacements suffice. Place a new minimum or a new maximum at i.
In the interior ranks these expose different adjacent values of the remainder. -/
theorem selection_sensitive {xs : List ℤ} {i k : ℕ} (hk : k < xs.length)
    (hi : i < xs.length) (hn : xs.Nodup) :
    ∃ z, (xs.set i z).Nodup ∧ select k (xs.set i z) ≠ select k xs := by
  let ys := xs.eraseIdx i
  have hxs : xs ≠ [] := List.length_pos_iff.mp (by omega)
  let a := select0 xs - 1
  let b := greatest xs + 1
  have ha : ∀ x ∈ xs, a < x := by
    intro x hx
    have := (minimum_spec hxs).2 x hx
    unfold a
    omega
  have hb : ∀ x ∈ xs, x < b := by
    intro x hx
    have := (greatest_spec hxs).2 x hx
    unfold b
    omega
  have hay : ∀ x ∈ [a], ∀ y ∈ ys, x ≤ y := by
    intro x hx y hy
    rw [List.mem_singleton.mp hx]
    exact (ha y ((List.eraseIdx_sublist xs i).subset hy)).le
  have hby : ∀ y ∈ ys, ∀ x ∈ [b], y ≤ x := by
    intro y hy x hx
    rw [List.mem_singleton.mp hx]
    exact (hb y ((List.eraseIdx_sublist xs i).subset hy)).le
  have hlo : select k (xs.set i a) = if k < 1 then select k [a] else select (k - 1) ys :=
    (select_perm k (List.set_perm_cons_eraseIdx hi a)).trans (select_append k hay)
  have hhi : select k (xs.set i b) =
      if k < ys.length then select k ys else select (k - ys.length) [b] :=
    (select_perm k ((List.set_perm_cons_eraseIdx hi b).trans
      (List.perm_append_comm (l₁ := [b]) (l₂ := ys)))).trans (select_append k hby)
  by_contra! h
  have h₁ := h a (hn.set (fun hx => (lt_irrefl _) (ha a hx)))
  have h₂ := h b (hn.set (fun hx => (lt_irrefl _) (hb b hx)))
  rw [h₁] at hlo
  rw [h₂] at hhi
  have hy : ys.length = xs.length - 1 := List.length_eraseIdx_of_lt hi
  have hx := select_mem hk
  split at hlo
  · next h0 =>
      rw [hlo, List.mem_singleton.mp (select_mem (show k < [a].length from h0))] at hx
      exact (lt_irrefl _) (ha a hx)
  · split at hhi
    · next hu =>
        have e := (select_inj (hn.eraseIdx i) (show k - 1 < ys.length by omega)
          hu).mp (hlo.symm.trans hhi)
        omega
    · have hlast : k - ys.length < [b].length := by simp; omega
      rw [hhi, List.mem_singleton.mp (select_mem hlast)] at hx
      exact (lt_irrefl _) (hb b hx)

/-! ## 3.5. Linear-time reduction to a lower median -/

/-- Two scans find the extrema. The output has length 2n−1 on valid inputs.
Padding by copies of actual extrema works in orders with endpoints and ties. -/
def reduce_select_median (k : ℕ) (xs : List α) :=
  List.replicate (xs.length - 1 - k) (select0 xs) ++
    (xs ++ List.replicate k (greatest xs))

theorem reduction_correct {k : ℕ} {xs : List α} (hk : k < xs.length) :
    reduce_select_median k xs ≠ [] ∧ median (reduce_select_median k xs) = select k xs := by
  let l := List.replicate (xs.length - 1 - k) (select0 xs)
  let r := List.replicate k (greatest xs)
  have h : xs ≠ [] := List.length_pos_iff.mp (by omega)
  have h₂ : ∀ x ∈ xs, ∀ y ∈ r, x ≤ y := by
    intro x hx y hy
    rw [(List.mem_replicate.mp hy).2]
    exact (greatest_spec h).2 x hx
  have h₁ : ∀ x ∈ l, ∀ y ∈ xs ++ r, x ≤ y := by
    intro x hx y hy
    rw [(List.mem_replicate.mp hx).2]
    rcases List.mem_append.mp hy with H|H
    · exact (minimum_spec h).2 y H
    · exact h₂ _ (minimum_spec h).1 _ H
  have hl : l.length = xs.length - 1 - k := List.length_replicate
  have hr : r.length = k := List.length_replicate
  have hs : (l ++ (xs ++ r)).length = 2 * xs.length - 1 := by
    rw [List.length_append, List.length_append, hl, hr]
    omega
  change l ++ (xs ++ r) ≠ [] ∧ median (l ++ (xs ++ r)) = _
  constructor
  · rw [← List.length_pos_iff]; omega
  · rw [median, hs, select_append _ h₁, if_neg (by omega),
      show (2 * xs.length - 1 - 1) / 2 - l.length = k by omega, select_append _ h₂, if_pos hk]

/-! ## 3.7. An infinite family with over 70 percent above the pivot -/

/-- Each new pair of groups has medians 0 and 1 and seven positive entries.
A final singleton with median zero tips the element ratio above 7/10. -/
def tightFamily : ℕ → List ℕ
  | 0 => [1,1,1,1,1,0]
  | n+1 => 0 :: 0 :: 0 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: 1 :: tightFamily n

theorem tight_lengths (n : ℕ) :
    (tightFamily n).length = 10*n+6 ∧ (upper 0 (tightFamily n)).length = 7*n+5 := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp [tightFamily, upper] at ih ⊢
    omega

private theorem tight_medians (n : ℕ) :
    let ms := (chop 5 (tightFamily n)).map median
    ms.length = 2*n+2 ∧ (upper 0 ms).length = n+1 := by
  induction n with
  | zero =>
    have h : chop 5 (tightFamily 0) = [[1,1,1,1,1],[0]] := by simp [tightFamily, chop]
    rw [h]
    decide
  | succ n ih =>
    have h : chop 5 (tightFamily (n+1)) =
        [0,0,0,1,1] :: [1,1,1,1,1] :: chop 5 (tightFamily n) := by
      rw [tightFamily, chop, if_neg (by simp)]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero]
      rw [chop, if_neg (by simp)]
      simp
    rw [h]
    have hm : median [0,0,0,1,1] = 0 := by decide
    have hn : median [1,1,1,1,1] = 1 := by decide
    simp [hm, hn, upper] at ih ⊢
    omega

theorem tight_mom (n : ℕ) : mom (tightFamily n) = 0 := by
  let ms := (chop 5 (tightFamily n)).map median
  have he : ms.length = 2*n+2 := (tight_medians n).1
  have hu : (upper 0 ms).length = n+1 := (tight_medians n).2
  have hk : (ms.length - 1) / 2 < ms.length := by omega
  apply rank_unique hk (select_rank hk)
  constructor
  · simp
  · change (upper 0 ms).length < _
    omega

theorem tight_family (n : ℕ) :
    (tightFamily n).length < (tightFamily (n+1)).length ∧
    7 * (tightFamily n).length < 10 * (upper (mom (tightFamily n)) (tightFamily n)).length := by
  rw [tight_mom, (tight_lengths n).1, (tight_lengths (n+1)).1, (tight_lengths n).2]
  omega

end FunctionalAlgorithms.Selection
