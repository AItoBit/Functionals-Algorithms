import BinaryTrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Arrays via Braun trees
Chapter 11 of *Functional Algorithms, Verified!* (2021 draft, pp. 121–141).
Array indices are zero-based, tree paths one-based and least-significant bit first.
An optional lookup makes a missing entry explicit, with no default required.
-/

namespace FunctionalAlgorithms.BraunTrees

open FunctionalAlgorithms.BinaryTrees
open BinaryTrees.Tree
local notation "Tree" => BinaryTrees.Tree
variable {α : Type*} {l r t : Tree α}

/-! ## 11.2 Size balance and height -/

def braun : Tree α → Prop
  | leaf => True
  | node l _ r => (size l = size r ∨ size l = size r + 1) ∧ braun l ∧ braun r

/-- Lemma 11.1, allowing equally sized children too. -/
theorem acomplete_join (x : α) (hl : acomplete l) (hr : acomplete r)
    (h : size l = size r ∨ size l = size r + 1) : acomplete (node l x r) := by
  rw [acomplete, height, min_height, acomplete_height hl, acomplete_height hr,
    acomplete_min_height hl, acomplete_min_height hr, size1_eq, size1_eq]
  have hm : size r + 1 ≤ size l + 1 := by omega
  rw [max_eq_left (Nat.clog_mono_right 2 hm), min_eq_right (Nat.log_mono_right hm)]
  have he := Nat.lt_pow_succ_log_self Nat.one_lt_two (size r + 1)
  have hc : Nat.clog 2 (size l + 1) ≤ Nat.log 2 (size r + 1) + 1 :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (by omega)
  omega

/-- Lemma 11.2. -/
theorem braun_acomplete (h : braun t) : acomplete t := by
  induction t with
  | leaf => exact Nat.zero_le _
  | node l a r il ir => exact acomplete_join a (il h.2.1) (ir h.2.2) h.1

/-- Exercise 11.1, proved without almost-completeness. -/
theorem pow_height_bound (h : braun t) : 2 ^ height t ≤ 2 * size t + 1 := by
  induction t with
  | leaf => exact le_rfl
  | node l a r il ir =>
    rw [size, height, pow_succ]
    have := il h.2.1
    have := ir h.2.2
    have := h.1
    rcases le_total (height l) (height r) with hm | hm
    · rw [max_eq_right hm]; omega
    · rw [max_eq_left hm]
      cases he : height l with
      | zero => simp; omega
      | succ k =>
        have hb := il h.2.1
        rw [he, pow_succ] at hb
        rw [pow_succ 2 k]
        omega

theorem braun_height (h : braun t) : height t = Nat.clog 2 (size1 t) := by
  apply le_antisymm _ ((Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (size1_le_pow_height t))
  by_contra! hlt
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hlt
  rw [pow_succ] at hp
  have hu := Nat.le_pow_clog Nat.one_lt_two (size1 t)
  have hs := size1_eq t
  have := pow_height_bound h
  omega

/-- Exercise 11.5. -/
def lh : Tree α → ℕ
  | leaf => 0
  | node l _ _ => lh l + 1

theorem lh_eq_height (h : braun t) : lh t = height t := by
  induction t with
  | leaf => rfl
  | node l a r il ir =>
    have hrl : height r ≤ height l := by
      rw [braun_height h.2.1, braun_height h.2.2, size1_eq, size1_eq]
      have := h.1
      exact Nat.clog_mono_right _ (by omega)
    rw [lh, height, max_eq_left hrl, il h.2.1]

/-- Exercise 11.2. The recursive balancing routine consumes exactly
the two child sizes required by the Braun invariant. -/
theorem braun_bal {n : ℕ} {xs zs : List α} (hn : n ≤ xs.length)
    (hb : bal n xs = (t, zs)) : braun t := by
  induction n using Nat.strong_induction_on generalizing xs zs t with
  | h n ih =>
    by_cases hz : n = 0
    · simp [hz, bal] at hb
      rw [← hb.1]; trivial
    let m := n / 2
    let k := n - 1 - m
    have hm : m < n := by unfold m; omega
    have hk : k < n := by unfold k; omega
    obtain ⟨l, ys, hp⟩ : ∃ l ys, bal m xs = (l, ys) := ⟨_, _, rfl⟩
    obtain ⟨hx, sl⟩ := bal_correct (by omega : m ≤ xs.length) hp
    have hlen := congrArg List.length hx
    rw [List.length_append, length_inorder, sl] at hlen
    cases ys with
    | nil => simp only [List.length_nil] at hlen; omega
    | cons x ys =>
      rw [List.length_cons] at hlen
      have hy : k ≤ ys.length := by unfold k; omega
      obtain ⟨r, rs, hq⟩ : ∃ r rs, bal k ys = (r, rs) := ⟨_, _, rfl⟩
      have sr := (bal_correct hy hq).2
      have il := ih m hm (by omega) hp
      have ir := ih k hk hy hq
      unfold k m at hq sr
      unfold m at hp sl
      rw [bal, if_neg hz] at hb
      simp only [hp, hq, Prod.mk.injEq] at hb
      rw [← hb.1]
      exact ⟨by omega, il, ir⟩

/-! ## 11.3 Indexing, overwriting and extending -/

def splice : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: splice ys xs
termination_by xs ys => xs.length + ys.length
decreasing_by simp; omega

theorem length_splice (xs ys : List α) : (splice xs ys).length = xs.length + ys.length := by
  induction xs, ys using splice.induct with
  | case1 => simp [splice]
  | case2 x xs ys ih => rw [splice, List.length_cons, ih, List.length_cons]; omega

theorem get_splice (xs ys : List α) (h : ys.length ≤ xs.length)
    (g : xs.length ≤ ys.length + 1) (i : ℕ) :
    (splice xs ys)[i]? = if i % 2 = 0 then xs[i/2]? else ys[i/2]? := by
  induction xs, ys using splice.induct generalizing i with
  | case1 ys =>
    have : ys = [] := by simpa using h
    simp [this, splice]
  | case2 a xs ys ih =>
    rw [List.length_cons] at h g
    cases i with
    | zero => simp [splice]
    | succ i =>
      rw [splice, List.getElem?_cons_succ, ih (by omega) (by omega)]
      by_cases he : i % 2 = 0
      · rw [if_pos he, if_neg (by omega), show (i+1)/2 = i/2 by omega]
      · rw [if_neg he, if_pos (by omega), show (i+1)/2 = i/2+1 by omega, List.getElem?_cons_succ]

def list : Tree α → List α
  | leaf => []
  | node l x r => x :: splice (list l) (list r)

theorem length_list (t : Tree α) : (list t).length = size t := by
  induction t with
  | leaf => rfl
  | node l a r il ir => rw [list, List.length_cons, length_splice, il, ir, size]

def lookup1 : Tree α → ℕ → Option α
  | leaf, _ => none
  | node l a r, n => if n = 1 then some a
      else if n % 2 = 0 then lookup1 l (n/2) else lookup1 r (n/2)

def update1 (n : ℕ) (x : α) : Tree α → Tree α
  | leaf => node leaf x leaf
  | node l a r =>
    if n = 1 then node l x r
    else if n % 2 = 0 then node (update1 (n/2) x l) a r
    else node l a (update1 (n/2) x r)

def adds : List α → ℕ → Tree α → Tree α
  | [], _, t => t
  | x :: xs, n, t => adds xs (n+1) (update1 (n+1) x t)

/-- (11.1), also covering out-of-range indices. -/
theorem list_lookup (h : braun t) (i : ℕ) : (list t)[i]? = lookup1 t (i+1) := by
  induction t generalizing i with
  | leaf => simp [list, lookup1]
  | node l a r il ir =>
    have hs := h.1
    cases i with
    | zero => simp [list, lookup1]
    | succ i =>
      rw [list, List.getElem?_cons_succ, get_splice _ _ (by rw [length_list,length_list]; omega)
        (by rw [length_list,length_list]; omega), il h.2.1, ir h.2.2, lookup1, if_neg (show i + 1 + 1 ≠ 1 by omega),
        show (i+1+1)/2 = i/2 + 1 by omega]
      split <;> split <;> first | rfl | omega

/-- Exactly the indices from 1 through the node count are present. -/
theorem indices (h : braun t) (i : ℕ) : (lookup1 t (i+1)).isSome ↔ i < size t := by
  rw [← list_lookup h]; simp [length_list]

/-- (11.2). Flattening the optional results removes no entries. -/
theorem list_map_lookup (h : braun t) :
    (list t).map some = (List.range' 1 (size t)).map (lookup1 t) := by
  apply List.ext_getElem (by simp [length_list])
  intro i hi _
  simp at hi
  have he := list_lookup h i
  rw [List.getElem?_eq_getElem hi] at he
  simpa [List.getElem_range', Nat.add_comm] using he

/-- Both in-place replacement and the one-position extension (11.3–11.4). -/
theorem update1_spec (h : braun t) (n : ℕ) (x : α) (hn : 1 ≤ n) (hu : n ≤ size t + 1) :
    braun (update1 n x t) ∧ size (update1 n x t) = max (size t) n := by
  induction t generalizing n with
  | leaf =>
    rw [size] at hu
    simp [show n = 1 by omega, update1, braun, size]
  | node l a r il ir =>
    rw [size] at hu
    have hs := h.1
    rw [update1]
    split
    · exact ⟨h, by rw [size, size]; omega⟩
    · split
      · obtain ⟨b, s⟩ := il h.2.1 (n/2) (by omega) (by omega)
        rw [braun, size, size, s]
        exact ⟨⟨by omega, b, h.2.2⟩, by omega⟩
      · obtain ⟨b, s⟩ := ir h.2.2 (n/2) (by omega) (by omega)
        rw [braun, size, size, s]
        exact ⟨⟨by omega, h.2.1, b⟩, by omega⟩

theorem lookup1_update1 (h : braun t) (n m : ℕ) (x : α)
    (hn : 1 ≤ n) (hu : n ≤ size t + 1) (hm : 1 ≤ m) :
    lookup1 (update1 n x t) m = if n = m then some x else lookup1 t m := by
  induction t generalizing n m with
  | leaf =>
    rw [size] at hu
    simp [update1, lookup1, show n = 1 by omega, eq_comm]
  | node l a r il ir =>
    have hs := h.1
    rw [size] at hu
    rw [update1]
    by_cases e : n = 1
    · rw [if_pos e, lookup1, lookup1]
      by_cases em : m = 1
      · rw [if_pos em, if_pos (show n = m by omega)]
      · rw [if_neg em, if_neg (show n ≠ m by omega), if_neg em]
    rw [if_neg e]
    by_cases em : m = 1
    · split <;> simp [lookup1, em, e]
    by_cases en : n % 2 = 0
    · rw [if_pos en, lookup1, if_neg em, lookup1, if_neg em]
      split
      · rw [il h.2.1 _ _ (by omega) (by omega) (by omega)]
        split_ifs <;> first | rfl | omega
      · rw [if_neg (by omega)]
    · rw [if_neg en, lookup1, if_neg em, lookup1, if_neg em]
      split
      · rw [if_neg (by omega)]
      · rw [ir h.2.2 _ _ (by omega) (by omega) (by omega)]
        split_ifs <;> first | rfl | omega

theorem list_update1 (h : braun t) (i : ℕ) (x : α) (hi : i < size t) :
    list (update1 (i+1) x t) = (list t).set i x := by
  apply List.ext_getElem?
  intro j
  rw [list_lookup (update1_spec h _ _ (by omega) (by omega)).1, List.getElem?_set,
    length_list, if_pos hi, list_lookup h, lookup1_update1 h _ _ _ (by omega) (by omega) (by omega)]
  simp

/-- (11.5). -/
theorem list_extend (h : braun t) (x : α) :
    list (update1 (size t + 1) x t) = list t ++ [x] := by
  apply List.ext_getElem?
  intro j
  rw [list_lookup (update1_spec h _ _ (by omega) le_rfl).1,
    lookup1_update1 h _ _ _ (by omega) le_rfl (by omega), ← list_lookup h,
    List.getElem?_append, length_list]
  split_ifs <;> try rfl
  · omega
  · rw [show j - size t = 0 by omega]; rfl
  · rw [List.getElem?_eq_none (by rw [length_list]; omega),
      List.getElem?_eq_none (by simp; omega)]

theorem adds_spec (xs : List α) (h : braun t) :
    braun (adds xs (size t) t) ∧ list (adds xs (size t) t) = list t ++ xs ∧
    size (adds xs (size t) t) = size t + xs.length := by
  induction xs generalizing t with
  | nil => simp [adds, h]
  | cons x xs ih =>
    obtain ⟨b,s⟩ := update1_spec h (size t+1) x (by omega) le_rfl
    rw [max_eq_right (by omega)] at s
    have hi := ih b
    rw [s, list_extend h] at hi
    rw [adds, List.length_cons]
    simpa [List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using hi

/-! ## 11.4 Flexible arrays -/

def add_lo (x : α) : Tree α → Tree α
  | leaf => node leaf x leaf
  | node l a r => node (add_lo a r) x l

def merge : Tree α → Tree α → Tree α
  | leaf, r => r
  | node l x r, s => node s x (merge l r)

def del_lo : Tree α → Tree α
  | leaf => leaf
  | node l _ r => merge l r

def del_hi (n : ℕ) : Tree α → Tree α
  | leaf => leaf
  | node l a r => if n = 1 then leaf else if n % 2 = 0 then node (del_hi (n/2) l) a r
    else node l a (del_hi (n/2) r)

theorem add_lo_spec (x : α) (h : braun t) :
    braun (add_lo x t) ∧ size (add_lo x t) = size t + 1 ∧ list (add_lo x t) = x :: list t := by
  induction t generalizing x with
  | leaf => simp [add_lo, braun, size, list, splice]
  | node l a r il ir =>
    obtain ⟨hb, hs, hl⟩ := ir a h.2.2
    have := h.1
    rw [add_lo, braun, size, size, list, list, hs, hl, splice]
    exact ⟨⟨by omega, hb, h.2.1⟩, by omega, rfl⟩

theorem merge_spec (hl : braun l) (hr : braun r) (hd : size l = size r ∨ size l = size r + 1) :
    braun (merge l r) ∧ size (merge l r) = size l + size r ∧
    list (merge l r) = splice (list l) (list r) := by
  induction l generalizing r with
  | leaf => simp [merge, hr, size, list, splice]
  | node a x b ia ib =>
    obtain ⟨hb,hs,he⟩ := ia hl.2.1 hl.2.2 hl.1
    rw [size] at hd
    rw [merge, braun, size, size, list, list, hs, he, splice]
    exact ⟨⟨by omega, hr, hb⟩, by omega, rfl⟩

theorem del_lo_spec (h : braun t) :
    braun (del_lo t) ∧ size (del_lo t) = size t - 1 ∧ list (del_lo t) = (list t).tail := by
  cases t with
  | leaf => simp [del_lo, braun, size, list]
  | node l a r =>
    simpa only [del_lo, size, Nat.add_sub_cancel, list, List.tail_cons] using
      merge_spec h.2.1 h.2.2 h.1

theorem size_zero_iff (t : Tree α) : size t = 0 ↔ t = leaf := by
  cases t <;> simp [size]

/-- Recover the removed element as a witness to the inverse operation. -/
theorem del_hi_inverse (h : braun t) (ht : t ≠ leaf) :
    braun (del_hi (size t) t) ∧ size (del_hi (size t) t) + 1 = size t ∧
    ∃ x, update1 (size t) x (del_hi (size t) t) = t := by
  induction t with
  | leaf => contradiction
  | node l a r il ir =>
    have hd := h.1
    by_cases h₁ : size (node l a r) = 1
    · rw [size] at h₁
      have hl := (size_zero_iff l).mp (by omega)
      have hr := (size_zero_iff r).mp (by omega)
      subst l r
      exact ⟨by simp [size, del_hi, braun], rfl, a, rfl⟩
    rw [del_hi, if_neg h₁]
    rw [size] at h₁ ⊢
    split
    · obtain ⟨hb,hs,x,hx⟩ := il h.2.1 (by rw [ne_eq, ← size_zero_iff]; omega)
      rw [show (size l + size r + 1) / 2 = size l by omega, braun, size]
      refine ⟨⟨by omega,hb,h.2.2⟩, by omega, x, ?_⟩
      rw [update1, if_neg h₁, if_pos (by assumption),
        show (size l + size r + 1) / 2 = size l by omega, hx]
    · obtain ⟨hb,hs,x,hx⟩ := ir h.2.2 (by rw [ne_eq, ← size_zero_iff]; omega)
      rw [show (size l + size r + 1) / 2 = size r by omega, braun, size]
      refine ⟨⟨by omega,h.2.1,hb⟩, by omega, x, ?_⟩
      rw [update1, if_neg h₁, if_neg (by assumption),
        show (size l + size r + 1) / 2 = size r by omega, hx]

/-- (11.6) follows by cancelling the final append in (11.5). -/
theorem del_hi_spec (h : braun t) :
    braun (del_hi (size t) t) ∧ size (del_hi (size t) t) = size t - 1 ∧
    list (del_hi (size t) t) = (list t).dropLast := by
  by_cases ht : t = leaf
  · simp [ht, braun, size, del_hi, list]
  obtain ⟨hb,hs,x,hx⟩ := del_hi_inverse h ht
  have he := list_extend hb x
  rw [hs, hx] at he
  refine ⟨hb, by omega, ?_⟩
  conv => rhs; rw [he]
  simp

/-- Exercise 11.4. -/
def del_lo2 : Tree α → Tree α
  | leaf => leaf
  | node leaf _ r => r
  | node (node l a r) _ s => node s a (del_lo2 (node l a r))

theorem del_lo2_eq (t : Tree α) : del_lo2 t = del_lo t := by
  induction t using del_lo2.induct with
  | case1 | case2 => rfl
  | case3 _ _ _ _ _ ih => rw [del_lo2, ih, del_lo, del_lo, merge]

/-! ### Figures 11.1, 11.3–11.5. The public array carries its size. -/

abbrev Arr (β : Type*) := Tree β × ℕ
variable {ar : Arr α}

def invar (ar : Arr α) := braun ar.1 ∧ ar.2 = size ar.1
def len (ar : Arr α) := ar.2
def lookup (ar : Arr α) (i : ℕ) := lookup1 ar.1 (i+1)
def update (i : ℕ) (x : α) (ar : Arr α) : Arr α := (update1 (i+1) x ar.1, ar.2)
def array (xs : List α) : Arr α := (adds xs 0 leaf, xs.length)

theorem lookup_spec (h : invar ar) (i : ℕ) : lookup ar i = (list ar.1)[i]? :=
  (list_lookup h.1 i).symm

theorem len_spec (h : invar ar) : len ar = (list ar.1).length :=
  h.2.trans (length_list _).symm

theorem update_spec (h : invar ar) (i : ℕ) (x : α) (hi : i < len ar) :
    invar (update i x ar) ∧ list (update i x ar).1 = (list ar.1).set i x := by
  have hu : i < size ar.1 := h.2 ▸ (show i < ar.2 from hi)
  obtain ⟨b,s⟩ := update1_spec h.1 (i+1) x (by omega) (by omega)
  rw [max_eq_left hu] at s
  exact ⟨⟨b, h.2.trans s.symm⟩, list_update1 h.1 i x hu⟩

theorem array_spec (xs : List α) : invar (array xs) ∧ list (array xs).1 = xs := by
  obtain ⟨b,l,s⟩ := adds_spec xs (t := leaf) trivial
  exact ⟨⟨b, by simpa [size, array] using s.symm⟩, l⟩

namespace Flex

def pushLo (x : α) (ar : Arr α) : Arr α := (add_lo x ar.1, ar.2+1)
def popLo (ar : Arr α) : Arr α := (del_lo ar.1, ar.2-1)
def pushHi (x : α) (ar : Arr α) : Arr α := (update1 (ar.2+1) x ar.1, ar.2+1)
def popHi (ar : Arr α) : Arr α := (del_hi ar.2 ar.1, ar.2-1)

theorem pushLo_spec (x : α) (h : invar ar) :
    invar (pushLo x ar) ∧ list (pushLo x ar).1 = x :: list ar.1 := by
  obtain ⟨b,s,e⟩ := add_lo_spec x h.1
  exact ⟨⟨b, by simp only [pushLo, h.2, s]⟩, e⟩

theorem popLo_spec (h : invar ar) :
    invar (popLo ar) ∧ list (popLo ar).1 = (list ar.1).tail := by
  obtain ⟨b,s,e⟩ := del_lo_spec h.1
  exact ⟨⟨b, by simp only [popLo, h.2, s]⟩, e⟩

theorem pushHi_spec (x : α) (h : invar ar) :
    invar (pushHi x ar) ∧ list (pushHi x ar).1 = list ar.1 ++ [x] := by
  obtain ⟨b,s⟩ := update1_spec h.1 (size ar.1+1) x (by omega) le_rfl
  simp [invar, pushHi, h.2, s, b, list_extend h.1]

theorem popHi_spec (h : invar ar) :
    invar (popHi ar) ∧ list (popHi ar).1 = (list ar.1).dropLast := by
  obtain ⟨b,s,e⟩ := del_hi_spec h.1
  simp [invar, popHi, h.2, b, s, e]

end Flex

/-! ## 11.5.1 Fast size and its computation cost -/

def diff : Tree α → ℕ → ℕ
  | leaf, _ => 0
  | node l _ r, n => if n = 0 then 1
      else if n % 2 = 0 then diff r (n / 2 - 1) else diff l (n / 2)

def size_fast : Tree α → ℕ
  | leaf => 0
  | node l _ r => let n := size_fast r; 1 + 2 * n + diff l n

theorem diff_eq (h : braun t) (n : ℕ) (hn : size t = n ∨ size t = n + 1) :
    diff t n = size t - n := by
  induction t generalizing n with
  | leaf => simp [diff, size]
  | node l a r il ir =>
    rw [size] at hn
    have := h.1
    rw [diff, size]
    split
    · omega
    · split
      · rw [ir h.2.2 _ (by omega)]; omega
      · rw [il h.2.1 _ (by omega)]; omega

/-- Lemma 11.3. -/
theorem size_fast_eq (h : braun t) : size_fast t = size t := by
  induction t with
  | leaf => rfl
  | node l a r il ir =>
    have := h.1
    rw [size_fast, ir h.2.2, size]
    rw [diff_eq h.2.1 _ h.1]
    omega

/-- Exercise 11.6. A terminal branch costs zero. -/
def Tdiff : Tree α → ℕ → ℕ
  | leaf, _ => 0
  | node l _ r, n => if n = 0 then 0
      else 1 + if n % 2 = 0 then Tdiff r (n / 2 - 1) else Tdiff l (n / 2)

def Tsize_fast : Tree α → ℕ
  | leaf => 0
  | node l _ r => 1 + Tsize_fast r + Tdiff l (size_fast r)

theorem Tdiff_bound (t : Tree α) (n : ℕ) : Tdiff t n ≤ height t := by
  induction t generalizing n with
  | leaf => exact le_rfl
  | node l _ r il ir =>
    have := il (n/2)
    have := ir (n/2-1)
    rw [Tdiff, height]
    split_ifs <;> omega

theorem Tsize_fast_bound (t : Tree α) : Tsize_fast t ≤ height t ^ 2 := by
  induction t with
  | leaf => exact le_rfl
  | node l _ r il ir =>
    rw [Tsize_fast, height]
    have h₁ := Tdiff_bound l (size_fast r)
    have h₂ : height r ^ 2 ≤ max (height l) (height r) ^ 2 :=
      Nat.pow_le_pow_left (le_max_right _ _) _
    have h₃ : height l ≤ max (height l) (height r) := le_max_left _ _
    nlinarith

/-! ## 11.5.2 Initializing arrays with a fixed value -/

def braun2_of (x : α) (n : ℕ) : Tree α × Tree α :=
  if n = 0 then (leaf, node leaf x leaf)
  else
    let p := braun2_of x ((n-1)/2)
    if n % 2 = 1 then (node p.1 x p.1, node p.2 x p.1)
    else (node p.2 x p.1, node p.2 x p.2)
termination_by n
decreasing_by omega

def braun_of (x : α) (n : ℕ) := (braun2_of x n).1

/-- Left and right sizes are the two halves of the remaining n−1 nodes. -/
def braun_of_naive (x : α) (n : ℕ) : Tree α :=
  if n = 0 then leaf
  else node (braun_of_naive x (n/2)) x (braun_of_naive x ((n-1)/2))
termination_by n
decreasing_by all_goals omega

private def Copies (x : α) (t : Tree α) (n : ℕ) :=
  braun t ∧ size t = n ∧ list t = List.replicate n x

private theorem join_copies {x : α} {m n k : ℕ} (hl : Copies x l m) (hr : Copies x r n)
    (h : m = n ∨ m = n + 1) (hk : k = m + n + 1) : Copies x (node l x r) k := by
  obtain ⟨bl,sl,ll⟩ := hl
  obtain ⟨br,sr,lr⟩ := hr
  refine ⟨⟨by omega, bl, br⟩, by rw [size]; omega, ?_⟩
  rw [hk, list, ll, lr, List.replicate_succ]
  congr 1
  apply List.ext_getElem?
  intro i
  rw [get_splice _ _ (by simp; omega) (by simp; omega)]
  simp only [List.getElem?_replicate]
  split_ifs <;> first | rfl | omega

private theorem copies_pair (x : α) (n : ℕ) :
    Copies x (braun2_of x n).1 n ∧ Copies x (braun2_of x n).2 (n+1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [braun2_of]
    split
    · subst n; simp [Copies, braun, size, list, splice]
    · obtain ⟨hs,ht⟩ := ih ((n-1)/2) (by omega)
      dsimp only
      split
      · exact ⟨join_copies hs hs (by omega) (by omega), join_copies ht hs (by omega) (by omega)⟩
      · exact ⟨join_copies ht hs (by omega) (by omega), join_copies ht ht (by omega) (by omega)⟩

theorem braun2_of_spec (x : α) (n : ℕ) (he : braun2_of x n = (l, r)) :
    braun l ∧ size l = n ∧ list l = List.replicate n x ∧
    braun r ∧ size r = n + 1 ∧ list r = List.replicate (n+1) x := by
  have hp := copies_pair x n
  rw [he] at hp
  exact ⟨hp.1.1, hp.1.2.1, hp.1.2.2, hp.2⟩

theorem braun_of_spec (x : α) (n : ℕ) :
    braun (braun_of x n) ∧ size (braun_of x n) = n ∧ list (braun_of x n) = List.replicate n x :=
  (copies_pair x n).1

/-- Exercise 11.7. -/
theorem braun_of_naive_spec (x : α) (n : ℕ) :
    braun (braun_of_naive x n) ∧ size (braun_of_naive x n) = n ∧
      list (braun_of_naive x n) = List.replicate n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [braun_of_naive]
    split
    · subst n; exact ⟨trivial, rfl, rfl⟩
    · exact join_copies (ih (n/2) (by omega)) (ih ((n-1)/2) (by omega)) (by omega) (by omega)

/-! ### Exercise 11.3. Boolean paths -/

def nat_of : List Bool → ℕ
  | [] => 1
  | b :: bs => 2 * nat_of bs + if b then 1 else 0

def lookup_trie : Tree α → List Bool → Option α
  | leaf, _ => none
  | node _ a _, [] => some a
  | node l _ r, b :: bs => if b then lookup_trie r bs else lookup_trie l bs

def update_trie (bs : List Bool) (x : α) : Tree α → Tree α
  | leaf => node leaf x leaf
  | node l a r =>
    match bs with
    | [] => node l x r
    | b :: cs => if b then node l a (update_trie cs x r) else node (update_trie cs x l) a r

theorem nat_of_pos (bs : List Bool) : 0 < nat_of bs := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih => rw [nat_of]; omega

theorem lookup_trie_eq (t : Tree α) (bs : List Bool) :
    lookup_trie t bs = lookup1 t (nat_of bs) := by
  induction t generalizing bs with
  | leaf => rfl
  | node l a r il ir =>
    cases bs with
    | nil => simp [nat_of, lookup_trie, lookup1]
    | cons b bs =>
      have := nat_of_pos bs
      cases b <;> simp only [nat_of, lookup_trie, lookup1, Bool.false_eq_true, if_false, if_true,
        il, ir] <;> split_ifs <;> first | omega | congr 1; omega

theorem update_trie_eq (t : Tree α) (bs : List Bool) (x : α) :
    update_trie bs x t = update1 (nat_of bs) x t := by
  induction t generalizing bs with
  | leaf => simp [update1, update_trie]
  | node l a r il ir =>
    cases bs with
    | nil => simp [nat_of, update_trie, update1]
    | cons b bs =>
      have := nat_of_pos bs
      cases b <;> simp only [nat_of, update_trie, update1, Bool.false_eq_true, if_false, if_true,
        il, ir] <;> split_ifs <;> first | omega | congr 2; omega

/-! ## 11.5.3 Converting lists to Braun trees -/

def take_nths (i k : ℕ) : List α → List α
  | [] => []
  | x :: xs => if i = 0 then x :: take_nths (2^k - 1) k xs
    else take_nths (i-1) k xs

/-- The j-th result is the input at offset i and stride 2^k. -/
theorem nths_get (xs : List α) (i k j : ℕ) :
    (take_nths i k xs)[j]? = xs[i + 2^k * j]? := by
  induction xs generalizing i j with
  | nil => simp [take_nths]
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => simp [take_nths]
      | succ j =>
        rw [take_nths, if_pos rfl, List.getElem?_cons_succ, ih, Nat.mul_succ]
        have := Nat.two_pow_pos k
        rw [show 0 + (2^k * j + 2^k) = 2^k - 1 + 2^k*j + 1 by omega, List.getElem?_cons_succ]
    | succ i =>
      rw [take_nths, if_neg (by omega), ih, show i + 1 + 2^k * j = i + 2^k * j + 1 by omega,
        List.getElem?_cons_succ, Nat.add_sub_cancel]

/-- (11.7) -/
theorem nths_drop (i k j : ℕ) (xs : List α) :
    take_nths i k (xs.drop j) = take_nths (i+j) k xs := by
  apply List.ext_getElem?
  intro n
  rw [nths_get, nths_get, List.getElem?_drop, show j + (i + 2^k*n) = i+j+2^k*n by omega]

/-- (11.8) -/
theorem nths_zero (xs : List α) : take_nths 0 0 xs = xs :=
  List.ext_getElem? fun i => by simp [nths_get]

/-- (11.9) and (11.14) use the same alternating recurrence. -/
theorem nths_alternate (xs : List α) :
    splice (take_nths 0 1 xs) (take_nths 1 1 xs) = xs ∧
    ((take_nths 0 1 xs).length = (take_nths 1 1 xs).length ∨
     (take_nths 0 1 xs).length = (take_nths 1 1 xs).length + 1) := by
  induction xs with
  | nil => simp [take_nths, splice]
  | cons x xs ih =>
    simp only [take_nths, if_true, one_ne_zero, if_false, pow_one, Nat.reduceSub,
      splice, ih.1, List.length_cons]
    refine ⟨trivial, ?_⟩
    omega

/-- (11.10) -/
theorem nths_nths (i m j n : ℕ) (xs : List α) :
    take_nths i m (take_nths j n xs) = take_nths (i * 2^n + j) (m+n) xs := by
  apply List.ext_getElem?
  intro a
  rw [nths_get, nths_get, nths_get, pow_add]
  congr 1
  ring

/-- (11.11) -/
theorem nths_nil_iff (i k : ℕ) (xs : List α) :
    take_nths i k xs = [] ↔ xs.length ≤ i := by
  constructor
  · intro h
    have e := nths_get xs i k 0
    simpa [h] using e.symm
  · intro h
    apply List.ext_getElem?
    intro j
    rw [nths_get, List.getElem?_eq_none (by omega)]
    simp

/-- (11.12) -/
theorem nths_head (i k : ℕ) (xs : List α) : (take_nths i k xs).head? = xs[i]? := by
  simp [List.head?_eq_getElem?, nths_get]

/-- (11.13) -/
theorem nths_splice (xs ys : List α) (h : xs.length = ys.length ∨ xs.length = ys.length + 1) :
    take_nths 0 1 (splice xs ys) = xs ∧ take_nths 1 1 (splice xs ys) = ys := by
  constructor <;> apply List.ext_getElem? <;> intro i <;>
    rw [nths_get, get_splice xs ys (by omega) (by omega), pow_one]
  · rw [if_pos (by omega), show (0+2*i)/2 = i by omega]
  · rw [if_neg (by omega), show (1+2*i)/2 = i by omega]

def braun_list : Tree α → List α → Prop
  | leaf, xs => xs = []
  | node l x r, xs => xs.head? = some x ∧
      braun_list l (take_nths 1 1 xs) ∧ braun_list r (take_nths 2 1 xs)

/-- Lemma 11.4 with the converse, used in the fast inverse. -/
theorem braun_list_iff (t : Tree α) (xs : List α) :
    braun_list t xs ↔ braun t ∧ xs = list t := by
  induction t generalizing xs with
  | leaf => simp [braun_list, braun, list]
  | node l x r il ir =>
    rw [braun_list, il, ir, braun, list]
    constructor
    · rintro ⟨hh, ⟨hl,el⟩, hr,er⟩
      cases xs with
      | nil => contradiction
      | cons a xs =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        subst a
        simp only [take_nths, one_ne_zero, Nat.reduceEqDiff, if_false, Nat.reduceSub] at el er
        have ha := nths_alternate xs
        rw [el, er, length_list, length_list] at ha
        exact ⟨⟨ha.2, hl, hr⟩, congrArg (List.cons x) ha.1.symm⟩
    · rintro ⟨⟨hd,hl,hr⟩,rfl⟩
      have ha := nths_splice (list l) (list r) (by simpa only [length_list])
      simp [take_nths, ha, hl, hr]

/-- Read a missing subtree as an external leaf. -/
def treeAt (ts : List (Tree α)) (i : ℕ) := ts[i]?.getD leaf

def nodes : List (Tree α) → List α → List (Tree α) → List (Tree α)
  | _, [], _ => []
  | ls, x :: xs, rs => node (treeAt ls 0) x (treeAt rs 0) :: nodes ls.tail xs rs.tail

/-- (11.15) -/
theorem length_nodes (ls : List (Tree α)) (xs : List α) (rs : List (Tree α)) :
    (nodes ls xs rs).length = xs.length := by
  induction xs generalizing ls rs <;> simp [nodes, *]

/-- (11.16), including the external leaves used for padding. -/
theorem treeAt_nodes (ls : List (Tree α)) (xs : List α) (rs : List (Tree α))
    (i : ℕ) (hi : i < xs.length) :
    treeAt (nodes ls xs rs) i = node (treeAt ls i) xs[i] (treeAt rs i) := by
  induction xs generalizing i ls rs with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.length_cons] at hi
      have e := ih ls.tail rs.tail i (by omega)
      simpa [treeAt, nodes, List.getElem?_tail] using e

def brauns (k : ℕ) (xs : List α) : List (Tree α) :=
  if xs.isEmpty then []
  else
    let ts := brauns (k+1) (xs.drop (2^k))
    nodes ts (xs.take (2^k)) (ts.drop (2^k))
termination_by xs.length
decreasing_by
  rename_i h
  simp at h
  have := List.length_pos_of_ne_nil h
  have := Nat.two_pow_pos k
  rw [List.length_drop]
  omega

def brauns1 (xs : List α) := treeAt (brauns 0 xs) 0

/-- (11.17) -/
theorem length_brauns (k : ℕ) (xs : List α) :
    (brauns k xs).length = min xs.length (2^k) := by
  rw [brauns]
  split
  · next he => simp at he; simp [he]
  · simp [length_nodes, min_comm]

theorem treeAt_drop (ts : List (Tree α)) (i j : ℕ) :
    treeAt (ts.drop i) j = treeAt ts (i+j) := by simp [treeAt, List.getElem?_drop]

/-- Theorem 11.5 strengthened to allow padding on the incomplete last level. -/
theorem brauns_spec (k : ℕ) (xs : List α) (i : ℕ) (hi : i < 2 ^ k) :
    braun_list (treeAt (brauns k xs) i) (take_nths i k xs) := by
  induction xs using (measure List.length).wf.induction generalizing k i with
  | h xs ih =>
    by_cases h : i < xs.length
    · have hne : ¬ xs.isEmpty := by simp; intro he; simp [he] at h
      have hlen : (xs.drop (2^k)).length < xs.length := by rw [List.length_drop]; omega
      have ih₁ := ih _ hlen (k+1) i (by rw [pow_succ]; omega)
      have ih₂ := ih _ hlen (k+1) (2^k+i) (by rw [pow_succ]; omega)
      rw [nths_drop, Nat.add_comm i] at ih₁
      rw [nths_drop, show (2^k+i)+2^k = 2*2^k+i by omega] at ih₂
      rw [brauns, if_neg hne]
      rw [treeAt_nodes _ _ _ i (by rw [List.length_take]; omega), treeAt_drop, braun_list,
        nths_head, List.getElem?_eq_getElem h, List.getElem_take, nths_nths, nths_nths,
        one_mul, Nat.add_comm 1 k]
      exact ⟨rfl, ih₁, ih₂⟩
    · have hts : (brauns k xs).length ≤ i := by rw [length_brauns]; omega
      simp [treeAt, List.getElem?_eq_none hts, braun_list, nths_nil_iff, le_of_not_gt h]

/-- Corollary 11.6. -/
theorem brauns1_spec (xs : List α) : braun (brauns1 xs) ∧ list (brauns1 xs) = xs := by
  have h := brauns_spec 0 xs 0 (by decide)
  rw [nths_zero, braun_list_iff] at h
  exact ⟨h.1, h.2.symm⟩

def Tbrauns (k : ℕ) (xs : List α) : ℕ :=
  if xs.isEmpty then 0
  else 4 * min (2^k) xs.length + Tbrauns (k+1) (xs.drop (2^k))
termination_by xs.length
decreasing_by
  rename_i h
  simp at h
  have := List.length_pos_of_ne_nil h
  have := Nat.two_pow_pos k
  rw [List.length_drop]
  omega

/-- Lemma 11.7. -/
theorem Tbrauns_eq (k : ℕ) (xs : List α) : Tbrauns k xs = 4 * xs.length := by
  induction k, xs using Tbrauns.induct with
  | case1 k xs he => simp at he; simp [he, Tbrauns]
  | case2 k xs he ih => rw [Tbrauns, if_neg he, ih, List.length_drop]; omega

/-! ## 11.5.4 Linear conversion to a list -/

def isNode : Tree α → Bool
  | leaf => false
  | node _ _ _ => true

def left : Tree α → Tree α
  | leaf => leaf
  | node l _ _ => l

def right : Tree α → Tree α
  | leaf => leaf
  | node _ _ r => r

def value [Inhabited α] : Tree α → α
  | leaf => default
  | node _ x _ => x

def live (ts : List (Tree α)) := ts.filter isNode
def children (ts : List (Tree α)) := ts.map left ++ ts.map right
def mass (ts : List (Tree α)) := (ts.map size).sum

theorem mass_children (ts : List (Tree α)) :
    mass (children ts) + (live ts).length = mass ts := by
  simp only [children, mass, List.map_append, List.sum_append, live]
  induction ts with
  | nil => simp
  | cons t ts ih =>
    cases t <;> simp only [List.map_cons, List.sum_cons, List.filter_cons, isNode,
      Bool.false_eq_true, if_false, if_true, left, right, size, List.length_cons] <;> omega

theorem mass_live (ts : List (Tree α)) : mass (live ts) = mass ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t <;> simp [mass, live, isNode, size] at * <;> exact ih

theorem live_live (ts : List (Tree α)) : live (live ts) = live ts := by
  simp [live, List.filter_filter]

theorem mass_step (ts : List (Tree α)) :
    mass (children (live ts)) + (live ts).length = mass ts := by
  simpa only [live_live, mass_live] using mass_children (live ts)

theorem mass_lt (ts : List (Tree α)) (h : ¬ (live ts).isEmpty) :
    mass (children (live ts)) < mass ts := by
  have := mass_step ts
  have := List.length_pos_of_ne_nil (by simpa using h : live ts ≠ [])
  omega

def list_fast_rec [Inhabited α] (ts : List (Tree α)) : List α :=
  if (live ts).isEmpty then []
  else (live ts).map value ++ list_fast_rec (children (live ts))
termination_by mass ts
decreasing_by exact mass_lt ts (by assumption)

def list_fast [Inhabited α] (t : Tree α) := list_fast_rec [t]

def Tlist_fast_rec (ts : List (Tree α)) : ℕ :=
  ts.length + if (live ts).isEmpty then 0
    else 5 * (live ts).length + Tlist_fast_rec (children (live ts))
termination_by mass ts
decreasing_by exact mass_lt ts (by assumption)

theorem sum_scaled (ts : List (Tree α)) (k b : ℕ) :
    (ts.map (fun t => k * size t + b)).sum = k * mass ts + b * ts.length := by
  induction ts with
  | nil => simp [mass]
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons]
    simp only [mass, List.map_cons, List.sum_cons]
    ring

/-- (11.18) -/
theorem sum_children (ts : List (Tree α)) (k : ℕ) (h : ∀ t ∈ ts, t ≠ leaf) :
    (ts.map (fun t => k * size t)).sum =
    ((children ts).map (fun t => k * size t)).sum + k * ts.length := by
  have he : live ts = ts := by
    apply List.filter_eq_self.mpr
    intro t ht
    cases t with
    | leaf => exact False.elim (h _ ht rfl)
    | node => rfl
  have hm := mass_children ts
  rw [he] at hm
  have h₁ := sum_scaled ts k 0
  have h₂ := sum_scaled (children ts) k 0
  simp only [Nat.add_zero, Nat.zero_mul] at h₁ h₂
  rw [h₁, h₂, ← hm, Nat.mul_add]

/-- Theorem 11.9, with the additive unit charged once per entry. -/
theorem Tlist_fast_rec_bound (ts : List (Tree α)) :
    Tlist_fast_rec ts ≤ (ts.map (fun t => 7 * size t + 1)).sum := by
  rw [sum_scaled]
  induction ts using Tlist_fast_rec.induct with
  | case1 ts ih =>
    rw [Tlist_fast_rec]
    split
    · omega
    rename_i he
    specialize ih he
    have := mass_step ts
    have hc : (children (live ts)).length = 2 * (live ts).length := by simp [children, two_mul]
    omega

/-- Padding a frontier by external leaves changes neither its roots nor its
next live frontier. This avoids separate full and partial last-level proofs. -/
theorem live_map (f : Tree α → Tree α) (hf : f leaf = leaf) (ts : List (Tree α)) :
    live ((live ts).map f) = live (ts.map f) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    unfold live at ih ⊢
    cases t <;> simp [isNode, hf, List.filter_cons, ih]

theorem live_children (ts : List (Tree α)) :
    live (children (live ts)) = live (children ts) := by
  have e (xs ys : List (Tree α)) : live (xs ++ ys) = live xs ++ live ys :=
    List.filter_append _ _
  rw [children, children, e, e, live_map left rfl, live_map right rfl]

section
variable [Inhabited α]

theorem list_fast_live {ts us : List (Tree α)} (h : live ts = live us) :
    list_fast_rec ts = list_fast_rec us := by
  rw [list_fast_rec, h]
  conv => rhs; rw [list_fast_rec]

theorem list_fast_step (ts : List (Tree α)) :
    list_fast_rec ts = (live ts).map value ++ list_fast_rec (children ts) := by
  rw [list_fast_rec, ← list_fast_live (live_children ts)]
  split
  · next he =>
    rw [List.isEmpty_iff] at he
    rw [he]
    simp [children, list_fast_rec, live]
  · rfl

private theorem frontier (k : ℕ) (xs : List α) (i : ℕ)
    (h : braun_list t (take_nths i k xs)) :
    (isNode t = true ↔ i < xs.length) ∧ (∀ hi : i < xs.length, value t = xs[i]) ∧
    braun_list (left t) (take_nths (i + 2^k) (k+1) xs) ∧
    braun_list (right t) (take_nths (2^k + (i + 2^k)) (k+1) xs) := by
  cases t with
  | leaf =>
    rw [braun_list, nths_nil_iff] at h
    simp only [isNode, left, right, braun_list, nths_nil_iff, Bool.false_eq_true]
    have := Nat.two_pow_pos k
    exact ⟨iff_of_false id (by omega), fun hi => by omega, by omega, by omega⟩
  | node l x r =>
    rw [braun_list, nths_head, List.getElem?_eq_some_iff, nths_nths, nths_nths,
      one_mul, Nat.add_comm 1 k] at h
    obtain ⟨⟨hi,hx⟩,hl,hr⟩ := h
    rw [Nat.add_comm (2^k) i] at hl
    rw [show 2*2^k + i = 2^k + (i+2^k) by omega] at hr
    exact ⟨iff_of_true rfl hi, fun _ => hx.symm, hl, hr⟩

private theorem root_values (ts : List (Tree α)) (k : ℕ) (xs : List α)
    (hn : ts.length = 2 ^ k) (h : ∀ i (hi : i < ts.length),
      braun_list ts[i] (take_nths i k xs)) :
    (live ts).map value = xs.take (2^k) := by
  have e₁ : live (ts.take xs.length) = ts.take xs.length := by
    apply List.filter_eq_self.mpr
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.getElem_take]
    rw [List.length_take] at hi
    exact (frontier k xs i (h i (by omega))).1.mpr (by omega)
  have e₂ : live (ts.drop xs.length) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ht
    rw [List.getElem_drop]
    rw [List.length_drop] at hi
    rw [(frontier k xs _ (h (xs.length+i) (by omega))).1]
    omega
  have e : live ts = ts.take xs.length := by
    have eapp (us vs : List (Tree α)) : live (us ++ vs) = live us ++ live vs :=
      List.filter_append _ _
    conv => lhs; rw [← List.take_append_drop xs.length ts, eapp, e₁, e₂, List.append_nil]
  rw [e]
  apply List.ext_getElem (by simp [hn, min_comm])
  intro i hi _
  rw [List.getElem_map, List.getElem_take, List.getElem_take]
  rw [List.length_map, List.length_take] at hi
  exact (frontier k xs i (h i (by omega))).2.1 (by omega)

/-- Theorem 11.8. -/
theorem list_fast_rec_spec (ts : List (Tree α)) (k : ℕ) (xs : List α)
    (hn : ts.length = 2 ^ k) (h : ∀ i (hi : i < ts.length),
      braun_list ts[i] (take_nths i k xs)) : list_fast_rec ts = xs := by
  induction xs using (measure List.length).wf.induction generalizing ts k with
  | h xs ih =>
    have root := root_values ts k xs hn h
    by_cases hz : xs = []
    · subst xs
      have he : live ts = [] := by simpa using root
      rw [list_fast_rec, he]
      simp
    rw [list_fast_step, root]
    have hd : (xs.drop (2^k)).length < xs.length := by
      have := List.length_pos_of_ne_nil hz
      have := Nat.two_pow_pos k
      rw [List.length_drop]
      omega
    have hc : (children ts).length = 2^(k+1) := by simp [children, hn, pow_succ, Nat.mul_two]
    have hh : ∀ i (hi : i < (children ts).length),
        braun_list (children ts)[i] (take_nths i (k+1) (xs.drop (2^k))) := by
      intro i hi
      rw [nths_drop]
      unfold children
      by_cases he : i < ts.length
      · rw [List.getElem_append_left (by simp [he]), List.getElem_map]
        exact (frontier k xs i (h i he)).2.2.1
      · rw [List.getElem_append_right (by simp; omega), List.getElem_map]
        rw [hc, pow_succ] at hi
        have hr := (frontier k xs (i-ts.length) (h _ (by omega))).2.2.2
        rw [show 2^k + (i-ts.length+2^k) = i+2^k by omega] at hr
        simpa only [List.length_map] using hr
    rw [ih _ hd _ _ hc hh, List.take_append_drop]

theorem list_fast_eq (h : braun t) : list_fast t = list t := by
  apply list_fast_rec_spec [t] 0 _ rfl
  intro i hi
  have he : i = 0 := by simp at hi; omega
  subst i
  rw [nths_zero, braun_list_iff]
  exact ⟨h,rfl⟩

end

/-! ### Auxiliary splice identities from §§11.3–11.4 -/

theorem splice_snoc (xs ys : List α) (x : α) :
    (ys.length ≤ xs.length → splice (xs ++ [x]) ys = splice xs ys ++ [x]) ∧
    (xs.length ≤ ys.length + 1 → splice xs (ys ++ [x]) = splice xs ys ++ [x]) := by
  induction xs, ys using splice.induct with
  | case1 ys =>
    constructor
    · intro h
      have hy : ys = [] := by simpa using h
      simp [hy, splice]
    · simp [splice]
  | case2 a xs ys ih =>
    rw [List.length_cons]
    constructor
    · intro h
      rw [List.cons_append, splice, ih.2 h, splice, List.cons_append]
    · intro h
      rw [splice, ih.1 (by omega), splice, List.cons_append]

theorem splice_dropLast (xs ys : List α) :
    (splice xs ys).dropLast =
      if ys.length < xs.length then splice xs.dropLast ys else splice xs ys.dropLast := by
  induction xs, ys using splice.induct with
  | case1 ys => simp [splice]
  | case2 a xs ys ih =>
    by_cases hz : xs = []
    · subst xs
      cases ys with
      | nil => simp [splice]
      | cons y ys =>
        rw [splice, List.dropLast_cons_of_ne_nil (by simp [splice]), ih,
          if_pos (by simp), if_neg (by simp), splice]
    · rw [splice, List.dropLast_cons_of_ne_nil (by
        intro he
        have h := length_splice ys xs
        rw [he, List.length_nil] at h
        have := List.length_pos_of_ne_nil hz
        omega), ih, List.length_cons, List.dropLast_cons_of_ne_nil hz]
      split_ifs <;> first | omega | rw [splice]

theorem lookup1_zero (t : Tree α) : lookup1 t 0 = none := by
  induction t <;> simp [lookup1, *]

theorem lookup_after_update (h : braun t) (n m : ℕ) (x : α)
    (hn : 1 ≤ n) (hu : n ≤ size t) :
    lookup1 (update1 n x t) m = if n = m then some x else lookup1 t m := by
  by_cases hm : m = 0
  · subst m; simp [lookup1_zero, show n ≠ 0 by omega]
  exact lookup1_update1 h n m x hn (by omega) (by omega)

/-! ### Quantitative bounds for the original conversions
Charge a unit per call, including an empty branch. Lookup, update and deletion
at the high end traverse the same indexed path. -/

def Tpath : Tree α → ℕ → ℕ
  | leaf, _ => 1
  | node l _ r, n =>
    if n = 1 then 1 else 1 + if n % 2 = 0 then Tpath l (n/2) else Tpath r (n/2)

theorem Tpath_bound (t : Tree α) (n : ℕ) : Tpath t n ≤ height t + 1 := by
  induction t generalizing n with
  | leaf => exact le_rfl
  | node l x r il ir =>
    rw [Tpath, height]
    have := il (n/2)
    have := ir (n/2)
    split_ifs <;> omega

theorem Tpath_log (h : braun t) (n : ℕ) : Tpath t n ≤ Nat.clog 2 (size t + 1) + 1 := by
  rw [← size1_eq, ← braun_height h]
  exact Tpath_bound t n

def Tadds : List α → ℕ → Tree α → ℕ
  | [], _, _ => 1
  | x :: xs, n, t => 1 + Tpath t (n+1) + Tadds xs (n+1) (update1 (n+1) x t)

theorem Tadds_bound (xs : List α) (h : braun t) (n : ℕ) (hu : size t + xs.length ≤ n) :
    Tadds xs (size t) t ≤ xs.length * (Nat.clog 2 (n+1) + 2) + 1 := by
  induction xs generalizing t with
  | nil => simp [Tadds]
  | cons x xs ih =>
    rw [List.length_cons] at hu
    obtain ⟨hb,hs⟩ := update1_spec h (size t+1) x (by omega) le_rfl
    rw [max_eq_right (by omega)] at hs
    have hh := ih hb (by omega)
    rw [hs] at hh
    have hp := Tpath_log h (size t+1)
    have hm := Nat.clog_mono_right 2 (show size t+1 ≤ n+1 by omega)
    rw [Tadds, List.length_cons, Nat.succ_mul]
    omega

theorem Tarray_bound (xs : List α) :
    Tadds xs 0 leaf ≤ xs.length * (Nat.clog 2 (xs.length + 1) + 2) + 1 :=
  Tadds_bound xs (t := leaf) trivial _ (by simp [size])

def Tsplice : List α → List α → ℕ
  | [], _ => 1
  | _ :: xs, ys => 1 + Tsplice ys xs
termination_by xs ys => xs.length + ys.length
decreasing_by simp; omega

theorem Tsplice_bound (xs ys : List α) : Tsplice xs ys ≤ xs.length + ys.length + 1 := by
  induction xs, ys using splice.induct with
  | case1 => rw [Tsplice]; omega
  | case2 x xs ys ih => rw [Tsplice, List.length_cons]; omega

def Tlist : Tree α → ℕ
  | leaf => 1
  | node l _ r => 1 + Tlist l + Tlist r + Tsplice (list l) (list r)

theorem Tlist_bound (t : Tree α) : Tlist t ≤ (size t + 1) * (height t + 1) := by
  induction t with
  | leaf => exact le_rfl
  | node l x r il ir =>
    have hs := Tsplice_bound (list l) (list r)
    rw [length_list,length_list] at hs
    have hl := il.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (le_max_left (height l) (height r)) 1))
    have hr := ir.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (le_max_right (height l) (height r)) 1))
    rw [Tlist, size, height]
    linarith

theorem Tlist_log (h : braun t) : Tlist t ≤ (size t + 1) * (Nat.clog 2 (size t + 1) + 1) := by
  rw [← size1_eq t, ← braun_height h, size1_eq]
  exact Tlist_bound t

def Tbraun2_of (n : ℕ) : ℕ :=
  if n = 0 then 1 else 1 + Tbraun2_of ((n-1)/2)
termination_by n
decreasing_by omega

theorem Tbraun2_of_bound (n : ℕ) : Tbraun2_of n ≤ Nat.clog 2 (n+1) + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [Tbraun2_of]
    split
    · omega
    · rw [Nat.clog_of_two_le Nat.one_lt_two (show 2 ≤ n + 1 by omega)]
      have := ih ((n-1)/2) (by omega)
      have := Nat.clog_mono_right 2 (show (n-1)/2 + 1 ≤ (n + 1 + 2 - 1)/2 by omega)
      omega

end FunctionalAlgorithms.BraunTrees
