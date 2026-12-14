import Sorting

/-!
# Chapter 3. Selection

`select` is the specification by zero-based indexing after insertion sort.
`Inhabited` supplies the value at invalid indices, which are outside (3.1).
The executable algorithm `mom_select` uses proof-carrying recursion.
-/

namespace FunctionalAlgorithms.Selection
open FunctionalAlgorithms.Sorting

variable {α : Type*} [LinearOrder α]

/-- (3.1), with multiplicity counted by filtering the list. -/
def IsRank (k : ℕ) (xs : List α) (x : α) : Prop :=
  (xs.filter (· < x)).length ≤ k ∧ (xs.filter (x < ·)).length < xs.length - k

theorem rank_iff_multiset (k : ℕ) (xs : List α) (x : α) :
    IsRank k xs x ↔ ((mset xs).filter (· < x)).card ≤ k ∧
      ((mset xs).filter (x < ·)).card < xs.length - k := by
  simp [IsRank, mset, Multiset.filter_coe]

/-- (3.2) -/
theorem rank_filter_le (xs : List α) {x y : α} (h : x < y) :
    (mset xs).filter (· ≤ x) ≤ (mset xs).filter (· < y) :=
  Multiset.monotone_filter_right _ (fun _ hz => lt_of_le_of_lt hz h)

private theorem rank_not_lt {xs : List α} {k : ℕ} {x y : α}
    (hk : k < xs.length) (hx : IsRank k xs x) (hy : IsRank k xs y) : ¬ x < y := by
  intro h
  have hc := Multiset.card_le_card (rank_filter_le xs h)
  have he := congrArg Multiset.card (Multiset.filter_add_not (· ≤ x) (mset xs))
  simp only [not_le, Multiset.card_add, mset, Multiset.coe_card] at he
  have hx' := ((rank_iff_multiset ..).mp hx).2
  have hy' := ((rank_iff_multiset ..).mp hy).1
  unfold mset at hc hx' hy'
  omega

/-- Theorem 3.1. The two inequalities determine the selected value uniquely. -/
theorem rank_unique {xs : List α} {k : ℕ} {x y : α}
    (hk : k < xs.length) (hx : IsRank k xs x) (hy : IsRank k xs y) : x = y :=
  le_antisymm (le_of_not_gt (rank_not_lt hk hy hx)) (le_of_not_gt (rank_not_lt hk hx hy))

/-- The two intermediate multiset inclusions on page 36. -/
theorem rank_sides {xs : List α} {k : ℕ} (hs : sorted xs) (hk : k < xs.length) :
    (mset xs).filter (· < xs[k]) ≤ mset (xs.take k) ∧
    (mset xs).filter (xs[k] < ·) ≤ mset (xs.drop (k + 1)) := by
  have eq : xs.take k ++ xs[k] :: xs.drop (k+1) = xs := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have h := List.pairwise_append.mp (show sorted (xs.take k ++ xs[k] :: xs.drop (k+1))
    from eq.symm ▸ hs)
  have l : ∀ a ∈ xs.take k, ¬ xs[k] < a :=
    fun a ha => not_lt_of_ge (h.2.2 _ ha _ List.mem_cons_self)
  have r : ∀ a ∈ xs.drop (k+1), ¬ a < xs[k] :=
    fun a ha => not_lt_of_ge ((List.pairwise_cons.mp h.2.1).1 _ ha)
  have L := (Multiset.filter_eq_nil (p := (xs[k] < ·)) (s := mset (xs.take k))).mpr l
  have R := (Multiset.filter_eq_nil (p := (· < xs[k])) (s := mset (xs.drop (k+1)))).mpr r
  have H : mset xs = mset (xs.take k) + (xs[k] ::ₘ mset (xs.drop (k+1))) :=
    congrArg mset eq.symm
  rw [H, Multiset.filter_add, Multiset.filter_add, Multiset.filter_cons_of_neg _ (lt_irrefl _),
    Multiset.filter_cons_of_neg (p := (· < xs[k])) _ (lt_irrefl _), L, R, add_zero, zero_add]
  exact ⟨Multiset.filter_le .., Multiset.filter_le ..⟩

theorem rank_sorted {xs : List α} {k : ℕ} (hs : sorted xs) (hk : k < xs.length) :
    IsRank k xs xs[k] := by
  obtain ⟨l,r⟩ := rank_sides hs hk
  apply (rank_iff_multiset ..).mpr
  exact ⟨(Multiset.card_le_card l).trans (by simp [mset]),
    lt_of_le_of_lt (Multiset.card_le_card r) (by simp [mset]; omega)⟩

/-- (3.4) -/
theorem sort_perm {xs ys : List α} (h : xs.Perm ys) : isort xs = isort ys :=
  List.eq_of_perm_of_sorted ((List.perm_insertionSort _ _).trans
    (h.trans (List.perm_insertionSort _ _).symm)) (sorted_isort _) (sorted_isort _)

/-- (3.7) -/
theorem sort_append {ys zs : List α} (h : ∀ y ∈ ys, ∀ z ∈ zs, y ≤ z) :
    isort (ys ++ zs) = isort ys ++ isort zs := by
  refine List.eq_of_perm_of_sorted (r := (· ≤ ·)) ?_ (sorted_isort _) ?_
  · exact (List.perm_insertionSort _ _).trans
      ((List.perm_insertionSort _ _).append (List.perm_insertionSort _ _)).symm
  · exact List.pairwise_append.mpr ⟨sorted_isort _, sorted_isort _,
      fun y hy z hz => h y ((List.mem_insertionSort _).mp hy) z ((List.mem_insertionSort _).mp hz)⟩

variable [Inhabited α]

/-- (3.3) -/
def select (k : ℕ) (xs : List α) : α := (isort xs)[k]?.getD default

theorem select_index {xs : List α} {k : ℕ} (hk : k < xs.length) :
    select k xs = (isort xs)[k]'(by rwa [length_isort]) := by
  rw [select, List.getElem?_eq_getElem (by rwa [length_isort])]
  rfl

theorem select_mem {xs : List α} {k : ℕ} (hk : k < xs.length) : select k xs ∈ xs := by
  rw [select_index hk]
  exact (List.mem_insertionSort (· ≤ ·)).mp (List.getElem_mem _)

/-- Theorem 3.2. -/
theorem select_rank {xs : List α} {k : ℕ} (hk : k < xs.length) : IsRank k xs (select k xs) := by
  have h := rank_sorted (sorted_isort xs) (show k < (isort xs).length by rwa [length_isort])
  rw [← select_index hk, rank_iff_multiset, mset_isort, length_isort] at h
  rw [rank_iff_multiset]
  exact h

/-- (3.5) -/
theorem select_perm (k : ℕ) {xs ys : List α} (h : xs.Perm ys) : select k xs = select k ys := by
  rw [select, select, sort_perm h]

/-- (3.6), also true for the default outside the valid range. -/
theorem select_append (k : ℕ) {ys zs : List α} (h : ∀ y ∈ ys, ∀ z ∈ zs, y ≤ z) :
    select k (ys ++ zs) = if k < ys.length then select k ys else select (k - ys.length) zs := by
  simp only [select, sort_append h, List.getElem?_append, length_isort]
  split <;> rfl

/-! ## 3.1. The pivot need not be an input element. -/

abbrev lower (x : α) (xs : List α) := xs.filter (· < x)
abbrev equal (x : α) (xs : List α) := xs.filter (· = x)
abbrev upper (x : α) (xs : List α) := xs.filter (x < ·)

omit [Inhabited α] in
theorem partition_perm (x : α) (xs : List α) :
    xs.Perm (lower x xs ++ (equal x xs ++ upper x xs)) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rcases lt_trichotomy y x with h|h|h
    · simpa [lower, equal, upper, h, h.ne, not_lt_of_ge h.le] using ih.cons y
    · subst y
      simp only [lower, equal, upper, List.filter_cons, lt_self_iff_false, decide_false,
        decide_true, Bool.false_eq_true, if_false, if_true]
      exact (ih.cons x).trans List.perm_middle.symm
    · simp [lower, equal, upper, h, h.ne', not_lt_of_ge h.le]
      exact (ih.cons y).trans (List.perm_middle.symm.trans
        (List.Perm.append_left _ List.perm_middle.symm))

omit [Inhabited α] in
theorem partition_length (x : α) (xs : List α) :
    xs.length = (lower x xs).length + ((equal x xs).length + (upper x xs).length) := by
  simpa only [List.length_append] using (partition_perm x xs).length_eq

/-- Theorem 3.3, writing out the three components of partition3. -/
theorem select_recurrence {k : ℕ} {xs : List α} (_hk : k < xs.length) (x : α) :
    select k xs =
      if k < (lower x xs).length then select k (lower x xs)
      else if k < (lower x xs).length + (equal x xs).length then x
      else select (k - (lower x xs).length - (equal x xs).length) (upper x xs) := by
  have he : ∀ a ∈ equal x xs, a = x :=
    fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2
  have hg : ∀ a ∈ upper x xs, x < a :=
    fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2
  have h₁ : ∀ a ∈ lower x xs, ∀ b ∈ equal x xs ++ upper x xs, a ≤ b := by
    intro a ha b hb
    have hh : a < x := of_decide_eq_true (List.mem_filter.mp ha).2
    rcases List.mem_append.mp hb with H | H
    · exact (he b H).symm ▸ hh.le
    · exact (lt_trans hh (hg b H)).le
  have h₂ : ∀ a ∈ equal x xs, ∀ b ∈ upper x xs, a ≤ b :=
    fun a ha b hb => (he a ha).le.trans (hg b hb).le
  rw [select_perm _ (partition_perm x xs), select_append _ h₁, select_append _ h₂]
  by_cases h : k < (lower x xs).length
  · rw [if_pos h, if_pos h]
  rw [if_neg h, if_neg h]
  by_cases h' : k - (lower x xs).length < (equal x xs).length
  · rw [if_pos h', if_pos (by omega)]
    exact he _ (select_mem h')
  · rw [if_neg h', if_neg (by omega)]

def median (xs : List α) := select ((xs.length - 1) / 2) xs

theorem median_mem {xs : List α} (h : xs ≠ []) : median xs ∈ xs := by
  have hp := List.length_pos_iff.mpr h
  exact select_mem (by omega)

theorem median_bounds (xs : List α) :
    (lower (median xs) xs).length ≤ xs.length / 2 ∧
    (upper (median xs) xs).length ≤ xs.length / 2 := by
  by_cases h : xs = []
  · subst xs; simp [lower, upper]
  have hp := List.length_pos_iff.mpr h
  have hr : IsRank ((xs.length - 1) / 2) xs (median xs) := select_rank (by omega)
  change (lower (median xs) xs).length ≤ _ ∧ (upper (median xs) xs).length < _ at hr
  omega

/-! ## 3.2. Chunks and deterministic pivot guarantees -/

/-- The third equation is used only when both the width and the input are nonzero. -/
def chop {β : Type*} (w : ℕ) (xs : List β) : List (List β) :=
  if w = 0 ∨ xs.isEmpty then [] else xs.take w :: chop w (xs.drop w)
termination_by xs.length
decreasing_by
  simp only [not_or, List.isEmpty_iff] at *
  rw [List.length_drop]
  have : 0 < xs.length := List.length_pos_iff.mpr (by tauto)
  omega

section Chunks
variable {β : Type*} {w : ℕ}

theorem flatten_chop (hw : 0 < w) (xs : List β) : (chop w xs).flatten = xs := by
  rw [chop]
  split
  · next h => rcases h with h | h
              · omega
              · simp [List.isEmpty_iff.mp h]
  · next h =>
      have : 0 < xs.length := List.length_pos_iff.mpr (mt List.isEmpty_iff.mpr (not_or.mp h).2)
      rw [List.flatten_cons, flatten_chop hw (xs.drop w), List.take_append_drop]
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem mem_chop {xs ys : List β} (hy : ys ∈ chop w xs) :
    ys ≠ [] ∧ ys.length ≤ w := by
  rw [chop] at hy
  split at hy
  · simp at hy
  · next h =>
      have : 0 < xs.length := List.length_pos_iff.mpr (mt List.isEmpty_iff.mpr (not_or.mp h).2)
      have hw := (not_or.mp h).1
      rcases List.mem_cons.mp hy with rfl | hy'
      · rw [← List.length_pos_iff, List.length_take]
        omega
      · exact mem_chop hy'
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem length_chop (hw : 0 < w) (xs : List β) :
    (chop w xs).length = (xs.length + (w - 1)) / w := by
  rw [chop]
  split
  · next h =>
      have h' : xs = [] := List.isEmpty_iff.mp (h.resolve_left hw.ne')
      rw [h', List.length_nil, List.length_nil, zero_add, Nat.div_eq_of_lt (by omega)]
  · next h =>
      have : 0 < xs.length := List.length_pos_iff.mpr (mt List.isEmpty_iff.mpr (not_or.mp h).2)
      rw [List.length_cons, length_chop hw (xs.drop w), List.length_drop]
      by_cases hw' : w ≤ xs.length
      · rw [← Nat.add_div_right _ hw]
        congr 1
        omega
      · rw [Nat.div_eq_of_lt (show xs.length - w + (w - 1) < w by omega),
          show xs.length + (w - 1) = xs.length - 1 + w by omega,
          Nat.add_div_right _ hw, Nat.div_eq_of_lt (by omega)]
termination_by xs.length
decreasing_by rw [List.length_drop]; omega

theorem length_chop_five (xs : List β) : (chop 5 xs).length = (xs.length + 4) / 5 :=
  length_chop (by decide : 0 < 5) xs

end Chunks

def mom (xs : List α) := median ((chop 5 xs).map median)

theorem mom_mem {xs : List α} (h : xs ≠ []) : mom xs ∈ xs := by
  have hc : (chop 5 xs).map median ≠ [] := by
    rw [← List.length_pos_iff, List.length_map, length_chop_five]
    have := List.length_pos_iff.mpr h
    omega
  obtain ⟨ys,hy,e⟩ := List.mem_map.mp (median_mem hc)
  have hm : mom xs ∈ ys := by rw [mom, ← e]; exact median_mem (mem_chop hy).1
  have ha := List.mem_flatten.mpr (show ∃ zs ∈ chop 5 xs, mom xs ∈ zs from ⟨ys,hy,hm⟩)
  rwa [flatten_chop (by decide)] at ha

private theorem filter_length_mono {β : Type*} {p q : β → Prop}
    [DecidablePred p] [DecidablePred q] (xs : List β) (h : ∀ a, p a → q a) :
    (xs.filter (fun a => decide (p a))).length ≤
      (xs.filter (fun a => decide (q a))).length := by
  have hm : (mset xs).filter p ≤ (mset xs).filter q :=
    Multiset.monotone_filter_right _ h
  simpa only [mset, Multiset.filter_coe, Multiset.coe_card] using Multiset.card_le_card hm

/-- Count a baseline of half a group for every group, adding the remaining
allowance only when the group median lies on the selected side. -/
private theorem chunk_count {w : ℕ} (p : α → Bool)
    (side : ∀ ys : List α, p (median ys) ≠ true → (ys.filter p).length ≤ ys.length / 2)
    (xss : List (List α)) (hs : ∀ ys ∈ xss, ys.length ≤ w) :
    (xss.flatten.filter p).length ≤
    w / 2 * xss.length + (w - w / 2) * ((xss.map median).filter p).length := by
  induction xss with
  | nil => simp
  | cons ys yss ih =>
    have hy := hs ys List.mem_cons_self
    specialize ih (fun zs hz => hs zs (List.mem_cons_of_mem _ hz))
    rw [List.flatten_cons, List.filter_append, List.length_append, List.length_cons,
      Nat.mul_succ, List.map_cons, List.filter_cons]
    split
    · have h := List.length_filter_le p ys
      rw [List.length_cons, Nat.mul_succ]
      omega
    · next hn =>
        have hh := side ys hn
        omega

/-- Exercise 3.8. For groups of width w the bound is expressed using the
number of groups. It applies also to the last, possibly shorter, group. -/
theorem mom_bounds_general {w : ℕ} (hw : 0 < w) (xs : List α) :
    let g := (xs.length + (w - 1)) / w
    let pivot := median ((chop w xs).map median)
    let b := w / 2 * g + (w - w / 2) * (g / 2)
    (lower pivot xs).length ≤ b ∧ (upper pivot xs).length ≤ b := by
  let ms := (chop w xs).map median
  let M := median ms
  have hms : ms.length = (xs.length + (w - 1)) / w := by
    rw [show ms = _ from rfl, List.length_map, length_chop hw]
  have hs : ∀ ys ∈ chop w xs, ys.length ≤ w := fun _ h => (mem_chop h).2
  have h₁ : ∀ ys : List α, decide (median ys < M) ≠ true →
      (lower M ys).length ≤ ys.length / 2 := by
    intro ys hn
    have hh : M ≤ median ys := le_of_not_gt (fun h => hn (decide_eq_true h))
    exact (filter_length_mono (p := (· < M)) (q := (· < median ys))
      ys (fun _ h => lt_of_lt_of_le h hh)).trans (median_bounds ys).1
  have h₂ : ∀ ys : List α, decide (M < median ys) ≠ true →
      (upper M ys).length ≤ ys.length / 2 := by
    intro ys hn
    have hh : median ys ≤ M := le_of_not_gt (fun h => hn (decide_eq_true h))
    exact (filter_length_mono (p := (M < ·)) (q := (median ys < ·))
      ys (fun _ h => lt_of_le_of_lt hh h)).trans (median_bounds ys).2
  have hL := chunk_count (fun a => decide (a < M)) h₁ _ hs
  have hR := chunk_count (fun a => decide (M < a)) h₂ _ hs
  rw [flatten_chop hw, length_chop hw] at hL hR
  obtain ⟨l,r⟩ := median_bounds ms
  rw [hms] at l r
  exact ⟨hL.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ l) _),
    hR.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ r) _)⟩

/-- Theorem 3.4. The ceiling is computed entirely in natural numbers. -/
theorem mom_bounds (xs : List α) :
    (xs.filter (· < mom xs)).length ≤ (7 * xs.length + 9) / 10 + 3 ∧
    (xs.filter (mom xs < ·)).length ≤ (7 * xs.length + 9) / 10 + 3 := by
  have ⟨l,r⟩ := mom_bounds_general (by decide : 0 < 5) xs
  apply And.intro (l.trans _) (r.trans _) <;> omega

/-! ## 3.3. Total median-of-medians selection -/

abbrev slow_select (k : ℕ) (xs : List α) : α := select k xs
abbrev slow_median (xs : List α) : α := median xs

/-- All potential recursive inputs are strictly shorter. The strict bounds
for left and right use pivot membership, not rounded asymptotic estimates. -/
theorem mom_decreases {xs : List α} (h : 1 < xs.length) :
    ((chop 5 xs).map median).length < xs.length ∧
    (lower (mom xs) xs).length < xs.length ∧
    (upper (mom xs) xs).length < xs.length := by
  have hm := mom_mem (show xs ≠ [] from List.length_pos_iff.mp (by omega))
  refine ⟨?_, List.length_filter_lt_length_iff_exists.mpr ⟨_, hm, ?_⟩,
    List.length_filter_lt_length_iff_exists.mpr ⟨_, hm, ?_⟩⟩
  · rw [List.length_map, length_chop_five]; omega
  · simp
  · simp

private theorem upper_index {k n l e g : ℕ} (hk : k < n)
    (hs : n = l + (e + g)) (h : ¬ k < l + e) : k - l - e < g := by omega

/-- Simultaneous construction and correctness proof. The first recursive
result comes with its rank equation, which justifies the second call.
The proof fields are erased during execution. `c + 1` is the cutoff. -/
def certified (c k : ℕ) (xs : List α) :
    {a : α // k < xs.length → a = select k xs} :=
  if h : xs.length ≤ c + 1 then ⟨slow_select k xs, fun _ => rfl⟩
  else
    let ms := (chop 5 xs).map slow_median
    let i := (ms.length - 1) / 2
    have hlen : 1 < xs.length := by omega
    have hms : ms.length < xs.length := (mom_decreases hlen).1
    have hi : i < ms.length := by
      unfold i ms
      rw [List.length_map, length_chop_five]
      omega
    let pivot := certified c i ms
    have hp : pivot.val = mom xs := pivot.property hi
    let ls := lower pivot.val xs
    let es := equal pivot.val xs
    let gs := upper pivot.val xs
    have hl : ls.length < xs.length := by
      unfold ls; rw [hp]; exact (mom_decreases hlen).2.1
    have hg : gs.length < xs.length := by
      unfold gs; rw [hp]; exact (mom_decreases hlen).2.2
    if h₁ : k < ls.length then
      let v := certified c k ls
      ⟨v.val, fun hk => by
        rw [select_recurrence hk pivot.val, if_pos h₁]
        exact v.property h₁⟩
    else if h₂ : k < ls.length + es.length then
      ⟨pivot.val, fun hk => by
        rw [select_recurrence hk pivot.val, if_neg h₁, if_pos h₂]⟩
    else
      let v := certified c (k - ls.length - es.length) gs
      ⟨v.val, fun hk => by
        rw [select_recurrence hk pivot.val, if_neg h₁, if_neg h₂]
        have hsum : xs.length = ls.length + (es.length + gs.length) :=
          partition_length pivot.val xs
        exact v.property (upper_index hk hsum h₂)⟩
termination_by xs.length
decreasing_by all_goals assumption

/-- The book uses a cutoff of twenty. -/
def mom_select (k : ℕ) (xs : List α) : α := (certified 19 k xs).val

/-- Theorems 3.5 and 3.6. Structural decrease of the length measure is
checked in the definition of `certified`, so no termination premise remains. -/
theorem mom_select_eq {k : ℕ} {xs : List α} (hk : k < xs.length) :
    mom_select k xs = select k xs := (certified 19 k xs).property hk

theorem mom_select_rank {k : ℕ} {xs : List α} (hk : k < xs.length) :
    IsRank k xs (mom_select k xs) := by
  rw [mom_select_eq hk]
  exact select_rank hk

/-- Exercise 3.6. Every positive cutoff suffices, even one. -/
theorem positive_cutoff_correct (c k : ℕ) (xs : List α) (hk : k < xs.length) :
    (certified c k xs).val = select k xs :=
  (certified c k xs).property hk

/-- With cutoff zero, a singleton requests precisely itself as the first
recursive problem (same input and rank). -/
theorem zero_cutoff_self_call (a : α) :
    let ms := (chop 5 [a]).map slow_median
    ms = [a] ∧ (ms.length - 1) / 2 = 0 := by
  have h : slow_median [a] = a := List.mem_singleton.mp (median_mem (by simp : [a] ≠ []))
  simp [chop, h]

end FunctionalAlgorithms.Selection
