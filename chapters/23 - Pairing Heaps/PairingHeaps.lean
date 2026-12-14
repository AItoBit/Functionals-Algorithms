import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic.Linarith

/-!
# Functional Algorithms, Verified! — Chapter 23, Pairing Heaps

April 4, 2021 draft, pp. 237–244 and Appendix B.9. The two representations
have separate namespaces. Costs and potential refer to the binary encoding.
-/

namespace FunctionalAlgorithms.PairingHeaps

variable {α : Type*}

/-! ## 23.1  Children represented by lists -/

namespace Lists

inductive Heap (α : Type*) where
  | empty
  | hp (key : α) (children : List (Heap α))

open Heap

def mset_heap : Heap α → Multiset α
  | empty => 0
  | hp x hs => {x} + (hs.map mset_heap).sum

def proper : Heap α → Prop
  | empty => True
  | hp _ hs => ∀ h ∈ hs, h ≠ empty ∧ proper h

variable [LinearOrder α]

def pheap : Heap α → Prop
  | empty => True
  | hp x hs => ∀ h ∈ hs, (∀ y ∈ mset_heap h, x ≤ y) ∧ pheap h

def get_min [Inhabited α] : Heap α → α
  | empty => default
  | hp x _ => x

def merge : Heap α → Heap α → Heap α
  | empty, h => h
  | hp x xs, empty => hp x xs
  | hp x xs, hp y ys =>
    if x < y then hp x (hp y ys :: xs) else hp y (hp x xs :: ys)

def insert (x : α) (h : Heap α) := merge (hp x []) h

def merge_pairs : List (Heap α) → Heap α
  | [] => empty
  | [h] => h
  | h :: g :: hs => merge (merge h g) (merge_pairs hs)

def del_min : Heap α → Heap α
  | empty => empty
  | hp _ hs => merge_pairs hs

def pass₁ : List (Heap α) → List (Heap α)
  | h :: g :: hs => merge h g :: pass₁ hs
  | hs => hs

def pass₂ : List (Heap α) → Heap α
  | [] => empty
  | h :: hs => merge h (pass₂ hs)

theorem two_pass (hs : List (Heap α)) : pass₂ (pass₁ hs) = merge_pairs hs := by
  induction hs using merge_pairs.induct with
  | case1 => rfl
  | case2 h => cases h <;> rfl
  | case3 _ _ _ ih => rw [pass₁, pass₂, ih, merge_pairs]

variable {h g : Heap α} {hs : List (Heap α)} {x : α}

theorem mset_merge (h g : Heap α) : mset_heap (merge h g) = mset_heap h + mset_heap g := by
  cases h <;> cases g <;> simp only [merge, mset_heap, zero_add, add_zero]
  split <;> simp only [mset_heap, List.map_cons, List.sum_cons] <;> ac_rfl

theorem mset_merge_pairs (hs : List (Heap α)) :
    mset_heap (merge_pairs hs) = (hs.map mset_heap).sum := by
  induction hs using merge_pairs.induct with
  | case1 | case2 => simp [merge_pairs, mset_heap]
  | case3 _ _ _ ih => simp [merge_pairs, mset_merge, ih, add_assoc]

theorem mset_insert (x : α) (h : Heap α) : mset_heap (insert x h) = {x} + mset_heap h := by
  rw [insert, mset_merge]
  simp [mset_heap]

theorem mset_del_min [Inhabited α] (h : Heap α) :
    mset_heap (del_min h) = mset_heap h - {get_min h} := by
  cases h with
  | empty => simp [del_min, mset_heap]
  | hp x hs =>
    rw [del_min, mset_merge_pairs, get_min, mset_heap, add_comm ({x} : Multiset α),
        Multiset.add_sub_cancel_right]

omit [LinearOrder α] in
theorem mem_children {y : α} : y ∈ (hs.map mset_heap).sum ↔ ∃ h ∈ hs, y ∈ mset_heap h := by
  induction hs <;> simp [*, Multiset.mem_add]

theorem root_lower (hh : pheap (hp x hs)) {a : α} (ha : a ≤ x) :
    ∀ z ∈ mset_heap (hp x hs), a ≤ z := by
  intro z hz
  rw [mset_heap, Multiset.mem_add, Multiset.mem_singleton, mem_children] at hz
  rcases hz with rfl | ⟨h, hm, hy⟩
  · exact ha
  · rw [pheap] at hh
    exact ha.trans ((hh h hm).1 _ hy)

omit [LinearOrder α] in
theorem get_min_mem [Inhabited α] (hne : h ≠ empty) : get_min h ∈ mset_heap h := by
  cases h <;> simp_all [get_min, mset_heap]

theorem minimum [Inhabited α] (hne : h ≠ empty) (hh : pheap h) :
    IsLeast {y | y ∈ mset_heap h} (get_min h) := by
  cases h with
  | empty => exact (hne rfl).elim
  | hp x hs =>
    exact ⟨get_min_mem hne, fun y hy => root_lower hh le_rfl y hy⟩

theorem pheap_merge (hh : pheap h) (hg : pheap g) : pheap (merge h g) := by
  cases h with
  | empty => exact hg
  | hp x xs =>
    cases g with
    | empty => exact hh
    | hp y ys =>
      rw [merge]
      split
      · next hxy =>
        rw [pheap]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨root_lower hg hxy.le, hg⟩
        · rw [pheap] at hh
          exact hh _ ht
      · next hyx =>
        rw [pheap]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨root_lower hh (le_of_not_gt hyx), hh⟩
        · rw [pheap] at hg
          exact hg _ ht

theorem pheap_merge_pairs (hh : ∀ h ∈ hs, pheap h) : pheap (merge_pairs hs) := by
  induction hs using merge_pairs.induct with
  | case1 => simp [merge_pairs, pheap]
  | case2 h => rw [merge_pairs]; exact hh h (by simp)
  | case3 h g hs ih =>
    rw [merge_pairs]
    exact pheap_merge (pheap_merge (hh h (by simp)) (hh g (by simp)))
      (ih (fun t ht => hh t (by simp [ht])))

theorem pheap_insert (x : α) (hh : pheap h) : pheap (insert x h) :=
  pheap_merge (by simp [pheap]) hh

theorem pheap_del_min (hh : pheap h) : pheap (del_min h) := by
  cases h with
  | empty => exact hh
  | hp x hs =>
    rw [del_min]
    rw [pheap] at hh
    exact pheap_merge_pairs (fun g hg => (hh g hg).2)

theorem proper_merge (hh : proper h) (hg : proper g) : proper (merge h g) := by
  cases h with
  | empty => exact hg
  | hp x xs =>
    cases g with
    | empty => exact hh
    | hp y ys =>
      rw [merge]
      split
      · rw [proper]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨by simp, hg⟩
        · rw [proper] at hh
          exact hh t ht
      · rw [proper]
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨by simp, hh⟩
        · rw [proper] at hg
          exact hg t ht

theorem proper_merge_pairs (hh : ∀ h ∈ hs, proper h) : proper (merge_pairs hs) := by
  induction hs using merge_pairs.induct with
  | case1 => simp [merge_pairs, proper]
  | case2 h => rw [merge_pairs]; exact hh h (by simp)
  | case3 h g hs ih =>
    rw [merge_pairs]
    exact proper_merge (proper_merge (hh h (by simp)) (hh g (by simp)))
      (ih (fun t ht => hh t (by simp [ht])))

theorem proper_insert (x : α) (hh : proper h) : proper (insert x h) :=
  proper_merge (by simp [proper]) hh

theorem proper_del_min (hh : proper h) : proper (del_min h) := by
  cases h with
  | empty => exact hh
  | hp x hs =>
    rw [del_min]
    rw [proper] at hh
    exact proper_merge_pairs (fun g hg => (hh g hg).2)

end Lists

end FunctionalAlgorithms.PairingHeaps

namespace FunctionalAlgorithms.PairingHeaps
variable {α : Type*}

/-! ## 23.2  Binary encoding (Figure 23.1)

A left edge enters the list of children. A right edge reaches the next sibling.
Only the root of a standalone heap must have no right sibling.
-/

namespace Binary

inductive Tree (α : Type*) where
  | leaf
  | N (children : Tree α) (key : α) (rest : Tree α)

open Tree

def size : Tree α → ℕ
  | leaf => 0
  | N l _ r => size l + size r + 1

def len : Tree α → ℕ
  | leaf => 0
  | N _ _ r => 1 + len r

def mset_tree : Tree α → Multiset α
  | leaf => 0
  | N l x r => {x} + (mset_tree l + mset_tree r)

def is_root : Tree α → Prop
  | leaf => True
  | N _ _ r => r = leaf

def empty : Tree α := leaf

def get_min [Inhabited α] : Tree α → α
  | leaf => default
  | N _ x _ => x

variable [LinearOrder α]

def Below (x : α) (t : Tree α) := ∀ y ∈ mset_tree t, x ≤ y

def pheap : Tree α → Prop
  | leaf => True
  | N l x r => Below x l ∧ pheap l ∧ pheap r

def link : Tree α → Tree α
  | N l x (N m y r) =>
    if x < y then N (N m y l) x r else N (N l x m) y r
  | t => t

def pass₁ : Tree α → Tree α
  | N l x (N m y r) => link (N l x (N m y (pass₁ r)))
  | t => t

def pass₂ : Tree α → Tree α
  | leaf => leaf
  | N l x r => link (N l x (pass₂ r))

/-- The nonempty case is used only when both inputs satisfy is_root. -/
def merge : Tree α → Tree α → Tree α
  | leaf, t => t
  | N l x r, leaf => N l x r
  | N l x _, N m y r => link (N l x (N m y r))

def insert (x : α) (t : Tree α) := merge (N leaf x leaf) t

def del_min : Tree α → Tree α
  | leaf => leaf
  | N l _ _ => pass₂ (pass₁ l)

variable {s t l m r : Tree α} {x y : α}

theorem size_link (t : Tree α) : size (link t) = size t := by
  cases t with
  | leaf => rfl
  | N l x r =>
    cases r with
    | leaf => rfl
    | N m y r => rw [link]; split <;> simp only [size] <;> omega

theorem size_pass₁ (t : Tree α) : size (pass₁ t) = size t := by
  induction t using pass₁.induct <;> simp [pass₁, size_link, size, *]

theorem size_pass₂ (t : Tree α) : size (pass₂ t) = size t := by
  induction t <;> simp [pass₂, size_link, size, *]

theorem size_merge (hs : is_root s) (ht : is_root t) :
    size (merge s t) = size s + size t := by
  cases s with
  | leaf => simp [merge, size]
  | N l x r =>
    rw [is_root] at hs
    subst r
    cases t with
    | leaf => simp [merge, size]
    | N m y r =>
      rw [is_root] at ht
      subst r
      rw [merge, size_link]
      simp only [size]
      omega

theorem root_pass₂ (t : Tree α) : is_root (pass₂ t) := by
  induction t with
  | leaf => trivial
  | N l x r _ ir =>
    rw [pass₂]
    cases h : pass₂ r with
    | leaf => rfl
    | N m y s =>
      rw [h, is_root] at ir
      subst s
      rw [link]
      split <;> rfl

theorem pass₂_nonempty (h : t ≠ leaf) : ∃ l x, pass₂ t = N l x leaf := by
  have hr := root_pass₂ t
  have hs := size_pass₂ t
  cases e : pass₂ t with
  | leaf =>
    rw [e] at hs
    cases t <;> simp_all [size]
  | N l x r =>
    rw [e, is_root] at hr
    exact ⟨l, x, by rw [hr]⟩

theorem root_merge (hs : is_root s) (ht : is_root t) : is_root (merge s t) := by
  cases s with
  | leaf => exact ht
  | N l x r =>
    cases t with
    | leaf => exact hs
    | N m y z =>
      rw [merge, link]
      split <;> exact ht

theorem root_insert (x : α) (ht : is_root t) : is_root (insert x t) :=
  root_merge (show is_root (N leaf x leaf) from rfl) ht

theorem root_del_min (t : Tree α) : is_root (del_min t) := by
  cases t with
  | leaf => trivial
  | N l x r => exact root_pass₂ _

theorem mset_link (t : Tree α) : mset_tree (link t) = mset_tree t := by
  cases t with
  | leaf => rfl
  | N l x s =>
    cases s with
    | leaf => rfl
    | N m y r => rw [link]; split <;> simp only [mset_tree] <;> ac_rfl

theorem mset_pass₁ (t : Tree α) : mset_tree (pass₁ t) = mset_tree t := by
  induction t using pass₁.induct <;> simp [pass₁, mset_link, mset_tree, *]

theorem mset_pass₂ (t : Tree α) : mset_tree (pass₂ t) = mset_tree t := by
  induction t <;> simp [pass₂, mset_link, mset_tree, *]

theorem mset_merge (hs : is_root s) (t : Tree α) :
    mset_tree (merge s t) = mset_tree s + mset_tree t := by
  cases s with
  | leaf => simp [merge, mset_tree]
  | N l x r =>
    rw [is_root] at hs
    subst r
    cases t with
    | leaf => simp [merge, mset_tree]
    | N m y z =>
      rw [merge, mset_link]
      simp [mset_tree]

theorem mset_insert (x : α) (t : Tree α) : mset_tree (insert x t) = {x} + mset_tree t := by
  rw [insert, mset_merge (show is_root (N leaf x leaf) from rfl)]
  simp [mset_tree]

theorem mset_del_min [Inhabited α] (ht : is_root t) :
    mset_tree (del_min t) = mset_tree t - {get_min t} := by
  cases t with
  | leaf => simp [del_min, mset_tree]
  | N l a r =>
    rw [is_root] at ht
    subst r
    rw [del_min, mset_pass₂, mset_pass₁, get_min, mset_tree, mset_tree, add_zero,
      add_comm ({a} : Multiset α), Multiset.add_sub_cancel_right]

theorem minimum [Inhabited α] (hr : is_root t) (h : pheap t) (hne : t ≠ leaf) :
    IsLeast {y | y ∈ mset_tree t} (get_min t) := by
  cases t with
  | leaf => exact (hne rfl).elim
  | N l x r =>
    rw [is_root] at hr
    subst r
    refine ⟨by simp [get_min, mset_tree], ?_⟩
    intro y hy
    simp only [Set.mem_setOf, mset_tree, add_zero, Multiset.mem_add, Multiset.mem_singleton] at hy
    exact hy.elim (fun e => e ▸ le_rfl) (h.1 y)

theorem below_child (xy : x ≤ y) (hy : Below y m) (hx : Below x l) : Below x (N m y l) := by
  intro z hz
  simp only [mset_tree, Multiset.mem_add, Multiset.mem_singleton] at hz
  rcases hz with rfl | hz | hz
  · exact xy
  · exact xy.trans (hy z hz)
  · exact hx z hz

theorem pheap_link (h : pheap t) : pheap (link t) := by
  cases t with
  | leaf => exact h
  | N l x s =>
    cases s with
    | leaf => exact h
    | N m y r =>
      obtain ⟨hx, hl, hy, hm, hr⟩ := h
      rw [link]
      split
      · next hxy => exact ⟨below_child hxy.le hy hx, ⟨hy, hm, hl⟩, hr⟩
      · next hyx => exact ⟨below_child (le_of_not_gt hyx) hx hy, ⟨hx, hl, hm⟩, hr⟩

theorem pheap_pass₁ (h : pheap t) : pheap (pass₁ t) := by
  induction t using pass₁.induct with
  | case1 _ _ _ _ _ ih =>
    obtain ⟨hx, hl, hy, hm, hr⟩ := h
    rw [pass₁]
    exact pheap_link ⟨hx, hl, hy, hm, ih hr⟩
  | case2 => rw [pass₁] <;> assumption

theorem pheap_pass₂ (h : pheap t) : pheap (pass₂ t) := by
  induction t with
  | leaf => exact h
  | N l x r _ ih =>
    rw [pass₂]
    exact pheap_link ⟨h.1, h.2.1, ih h.2.2⟩

theorem pheap_merge (hs : pheap s) (ht : pheap t) : pheap (merge s t) := by
  cases s with
  | leaf => exact ht
  | N l x r =>
    cases t with
    | leaf => exact hs
    | N m y z =>
      rw [merge]
      exact pheap_link ⟨hs.1, hs.2.1, ht⟩

theorem pheap_insert (x : α) (ht : pheap t) : pheap (insert x t) :=
  pheap_merge (by simp [pheap, Below, mset_tree]) ht

theorem pheap_del_min (ht : pheap t) : pheap (del_min t) := by
  cases t with
  | leaf => exact ht
  | N l x r => exact pheap_pass₂ (pheap_pass₁ ht.2.1)

end Binary

end FunctionalAlgorithms.PairingHeaps

namespace FunctionalAlgorithms.PairingHeaps.Binary
variable {α : Type*}
open Tree

/-! ### 23.2.1  Changes in potential -/

noncomputable def lg (n : ℕ) := Real.logb 2 n

noncomputable def potential : Tree α → ℝ
  | leaf => 0
  | N l x r => lg (size (N l x r)) + potential l + potential r

theorem lg_one : lg 1 = 0 := by simp [lg]

theorem lg_nonneg (n : ℕ) : 0 ≤ lg (n + 1) := by
  apply Real.logb_nonneg (by norm_num)
  exact_mod_cast Nat.succ_pos n

theorem lg_mono {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : lg m ≤ lg n :=
  Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hm) (by exact_mod_cast hmn)

theorem lg_sum_le (m n : ℕ) : lg (m + n + 1) ≤ lg (m + 1) + lg (n + 1) := by
  have h : m + n + 1 ≤ (m + 1) * (n + 1) := by nlinarith
  refine (lg_mono (Nat.succ_pos _) h).trans ?_
  unfold lg
  rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)]

theorem lg_pair {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    lg m + lg n + 2 ≤ 2 * lg (m + n) := by
  have hx : 0 < (m : ℝ) := by exact_mod_cast hm
  have hy : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show 0 < (m : ℝ) * n * 2^2 by positivity)
    (show (m : ℝ) * n * 2^2 ≤ ((m : ℝ) + n)^2 by nlinarith [sq_nonneg ((m : ℝ) - n)])
  have h2 : Real.logb 2 2 = 1 := by
    rw [Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  rw [Real.logb_mul (by positivity) (by norm_num), Real.logb_mul hx.ne' hy.ne',
      Real.logb_pow, Real.logb_pow, h2] at h
  norm_num at h
  unfold lg
  rw [Nat.cast_add]
  exact h

variable [LinearOrder α] {s t l m r : Tree α} {x y : α}

/-- Linking leaves the total size unchanged and changes one child rank. -/
theorem potential_link (l : Tree α) (x : α) (m : Tree α) (y : α) (r : Tree α) :
    potential (link (N l x (N m y r))) =
      lg (size (N l x (N m y r))) + lg (size l + size m + 1) +
        potential l + potential m + potential r := by
  rw [link]
  split
  · rw [potential, potential, show size (N (N m y l) x r) = size (N l x (N m y r))
          by simp only [size]; omega, size.eq_2 m y l]
    rw [add_comm (size m) (size l)]
    ring
  · rw [potential, potential, show size (N (N l x m) y r) = size (N l x (N m y r))
          by simp only [size]; omega, size.eq_2 l x m]
    ring

/-- Lemma 23.1. In fact insertion changes the potential by exactly this value. -/
theorem insert_potential_eq (x : α) (ht : is_root t) :
    potential (insert x t) - potential t = lg (size t + 1) := by
  cases t with
  | leaf => simp [insert, merge, potential, size]
  | N m y r =>
    rw [is_root] at ht
    subst r
    rw [insert, merge, potential_link]
    simp only [potential, size, add_zero, zero_add]
    ring

theorem insert_potential (x : α) (ht : is_root t) :
    potential (insert x t) - potential t ≤ lg (size t + 1) :=
  (insert_potential_eq x ht).le

/-- Lemma 23.2. The elementary product bound even removes the additive one. -/
theorem merge_potential (l : Tree α) (x : α) (m : Tree α) (y : α) :
    potential (merge (N l x leaf) (N m y leaf)) -
      potential (N l x leaf) - potential (N m y leaf) ≤
      lg (size (N l x leaf) + size (N m y leaf)) + 1 := by
  rw [merge, potential_link]
  simp only [potential, size, add_zero]
  rw [show size l + (size m + 1) + 1 = size l + 1 + (size m + 1) by omega]
  linarith [lg_sum_le (size l) (size m)]

/-- Lemma 23.4. The first pass releases potential in proportion to the
length of the sibling list. -/
theorem pass₁_potential (t : Tree α) :
    potential (pass₁ t) - potential t ≤ 2 * lg (size t + 1) - len t + 2 := by
  induction t using pass₁.induct with
  | case1 l x m y r ih =>
    rw [pass₁, potential_link, potential, potential.eq_2 m y r]
    simp only [size, size_pass₁, len, Nat.cast_add, Nat.cast_one]
    have h := lg_pair (Nat.succ_pos (size l + size m)) (Nat.succ_pos (size r))
    have hm := lg_mono (Nat.succ_pos (size r))
      (show size r + 1 ≤ size m + size r + 1 by omega)
    have hh := lg_mono (Nat.succ_pos (size l + size m + 1 + size r))
      (show size l + size m + 1 + size r + 1 ≤ size l + (size m + size r + 1) + 1 + 1 by omega)
    rw [show size l + size m + 1 + (size r + 1) = size l + size m + 1 + size r + 1 by omega] at h
    linarith
  | case2 u hu =>
    rw [pass₁]
    · have hlen : len u ≤ 1 := by
        cases u with
        | leaf => simp [len]
        | N l a r =>
          cases r with
          | leaf => simp [len]
          | N m b z => exact (hu _ _ _ _ _ rfl).elim
      have : (len u : ℝ) ≤ 1 := by exact_mod_cast hlen
      linarith [lg_nonneg (size u)]
    · exact hu

/-- Lemma 23.5. -/
theorem pass₂_potential (ht : t ≠ leaf) :
    potential (pass₂ t) - potential t ≤ lg (size t) := by
  induction t with
  | leaf => exact (ht rfl).elim
  | N l x r _ ih =>
    by_cases hr : r = leaf
    · subst r
      simpa [pass₂, link, size] using lg_nonneg (size l)
    · specialize ih hr
      obtain ⟨m, y, he⟩ := pass₂_nonempty hr
      have hs := size_pass₂ r
      rw [he, size, size, add_zero] at hs
      rw [he] at ih
      rw [pass₂, he, potential_link, potential]
      simp only [potential, size, add_zero, ← hs] at ih ⊢
      have hm := lg_mono (Nat.succ_pos (size l + size m))
        (show size l + size m + 1 ≤ size l + (size m + 1) + 1 by omega)
      linarith

/-- Corollary 23.6. -/
theorem pass₂_potential_all (t : Tree α) :
    potential (pass₂ t) - potential t ≤ lg (size t + 1) := by
  by_cases h : t = leaf
  · simp [h, pass₂, size, lg_one]
  · have hs : 0 < size t := by cases t <;> simp_all [size]
    exact (pass₂_potential h).trans (lg_mono hs (Nat.le_succ _))

/-- Theorem 23.3. -/
theorem del_min_potential (l : Tree α) (x : α) :
    potential (del_min (N l x leaf)) - potential (N l x leaf) ≤
      2 * lg (size l + 1) - len l + 2 := by
  have h := pass₂_potential_all (pass₁ l)
  rw [size_pass₁] at h
  rw [del_min, potential]
  simp only [size, potential, add_zero]
  linarith [pass₁_potential l]

/-! ### 23.2.2  Canonical costs (Appendix B.9) and amortized running times -/

def Tmerge (_ _ : Tree α) : ℕ := 1

def Tinsert (_ : α) (_ : Tree α) : ℕ := 1

def Tpass₁ : Tree α → ℕ
  | N _ _ (N _ _ r) => Tpass₁ r + 1
  | _ => 1

def Tpass₂ : Tree α → ℕ
  | leaf => 1
  | N _ _ r => Tpass₂ r + 1

def Tdel_min : Tree α → ℕ
  | leaf => 1
  | N l _ _ => Tpass₂ (pass₁ l) + Tpass₁ l + 1

theorem passes_cost (t : Tree α) : Tpass₂ (pass₁ t) + Tpass₁ t ≤ len t + 2 := by
  induction t using pass₁.induct with
  | case1 l x m y r ih =>
    rw [pass₁, link]
    split <;> simp only [Tpass₂, Tpass₁, len] <;> omega
  | case2 u hu =>
    cases u with
    | leaf => simp [pass₁, Tpass₁, Tpass₂, len]
    | N l a r =>
      cases r with
      | leaf => simp [pass₁, Tpass₁, Tpass₂, len]
      | N m b z => exact (hu _ _ _ _ _ rfl).elim

theorem insert_amortized (x : α) (ht : is_root t) :
    (Tinsert x t : ℝ) + potential (insert x t) - potential t ≤ lg (size t + 1) + 1 := by
  rw [Tinsert, Nat.cast_one]
  linarith [insert_potential x ht]

theorem merge_amortized (hs : is_root s) (ht : is_root t) :
    (Tmerge s t : ℝ) + potential (merge s t) - potential s - potential t ≤
      lg (size s + size t + 1) + 2 := by
  rw [Tmerge, Nat.cast_one]
  cases s with
  | leaf =>
    rw [merge, potential]
    linarith [lg_nonneg (size (leaf : Tree α) + size t)]
  | N l x r =>
    rw [is_root] at hs
    subst r
    cases t with
    | leaf =>
      rw [merge, show potential (leaf : Tree α) = 0 by rfl]
      linarith [lg_nonneg (size (N l x leaf) + size (leaf : Tree α))]
    | N m y z =>
      rw [is_root] at ht
      subst z
      have hp : 0 < size (N l x leaf) + size (N m y leaf) := by simp [size]
      linarith [merge_potential l x m y, lg_mono hp (Nat.le_succ _)]

theorem del_min_amortized (ht : is_root t) :
    (Tdel_min t : ℝ) + potential (del_min t) - potential t ≤
      2 * lg (size t + 1) + 5 := by
  cases t with
  | leaf => norm_num [Tdel_min, del_min, size, lg_one]
  | N l x r =>
    rw [is_root] at ht
    subst r
    have hc : (Tdel_min (N l x leaf) : ℝ) ≤ (len l : ℝ) + 3 := by
      exact_mod_cast (show Tdel_min (N l x leaf) ≤ len l + 3 by
        rw [Tdel_min]
        have := passes_cost l
        omega)
    have hm := lg_mono (Nat.succ_pos (size l))
      (show size l + 1 ≤ size (N l x leaf) + 1 by simp [size])
    linarith [del_min_potential l x]

end FunctionalAlgorithms.PairingHeaps.Binary
