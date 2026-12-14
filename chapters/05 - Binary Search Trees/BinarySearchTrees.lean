import BinaryTrees
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Interval.Set.Basic

/-!
# Binary search trees

Chapter 5 of *Functional Algorithms, Verified!* (April 4, 2021, pp. 61–74).
We prove the set laws directly and then derive a reusable specification via
strictly increasing inorder traversals. The final section augments nodes
with maximum endpoints and verifies interval and point queries.
-/

namespace FunctionalAlgorithms.BinarySearchTrees
open FunctionalAlgorithms.BinaryTrees
open Tree

variable {α β : Type*}

def nodes : Tree α → Set (Tree α × α × Tree α)
  | leaf => ∅
  | node l a r => {(l, a, r)} ∪ nodes l ∪ nodes r

def empty : Tree α := leaf

/-- On a leaf there is no minimum. This makes the operation total. -/
def split_min : Tree α → Option (α × Tree α)
  | leaf => none
  | node l a r =>
    match split_min l with
    | none => some (a, r)
    | some (b, l') => some (b, node l' a r)

def replaceRoot (l r : Tree α) : Tree α :=
  match split_min r with
  | none => l
  | some (b, r') => node l b r'

def join : Tree α → Tree α → Tree α
  | leaf, t => t
  | node l a r, leaf => node l a r
  | node l a r, node s b t =>
    match join r s with
    | leaf => node l a (node leaf b t)
    | node u x v => node (node l a u) x (node v b t)

def join0 : Tree α → Tree α → Tree α
  | leaf, t => t
  | node l a r, leaf => node l a r
  | node l a r, node s b t => node l a (node (join0 r s) b t)

theorem inorder_join (l r : Tree α) : inorder (join l r) = inorder l ++ inorder r := by
  induction l generalizing r with
  | leaf => rfl
  | node l a u _ ih =>
    cases r with
    | leaf => simp [join, inorder]
    | node v b r =>
      calc
        _ = inorder l ++ a :: (inorder (join u v) ++ b :: inorder r) := by
          cases h : join u v <;> simp [join, h, inorder]
        _ = _ := by simp [ih, inorder]

/-- Exercise 5.2. The improved join keeps the middle root high. -/
theorem height_join (l r : Tree α) : height (join l r) ≤ max (height l) (height r) + 1 := by
  induction l generalizing r with
  | leaf => simp [join, height]
  | node l a u _ ih =>
    cases r with
    | leaf => simp [join, height]
    | node v b r =>
      specialize ih v
      cases h : join u v <;> rw [h] at ih <;> simp only [height] at ih <;>
        simp only [join, h, height] <;> omega

theorem height_join0 (l r : Tree α) : height (join0 l r) ≤ height l + height r := by
  induction l generalizing r with
  | leaf => simp [join0, height]
  | node l a u _ ih =>
    cases r with
    | leaf => simp [join0, height]
    | node v b r =>
      specialize ih v
      simp only [join0, height]
      omega

theorem height_join0_complete {l r : Tree α} (hl : complete l) (hr : complete r) :
    height (join0 l r) = height l + height r := by
  induction l generalizing r with
  | leaf => simp [join0, height]
  | node l a u _ ih =>
    cases r with
    | leaf => simp [join0, height]
    | node v b r =>
      obtain ⟨hl, _, hu⟩ := hl
      obtain ⟨hr, hv, _⟩ := hr
      rw [join0, height, height, ih hu hv, height, height]
      omega

theorem split_none {t : Tree α} : split_min t = none ↔ t = leaf := by
  cases t with
  | leaf => simp [split_min]
  | node l a r => cases split_min l <;> simp_all [split_min] <;> split <;> simp

theorem height_split_min {t u : Tree α} {x : α} (h : split_min t = some (x, u)) :
    height u ≤ height t := by
  induction t generalizing u with
  | leaf => contradiction
  | node l a r ih _ =>
    rw [split_min] at h
    split at h
    · cases h
      rw [height]
      omega
    · rename_i y v he
      cases h
      have := ih he
      simp only [height]
      omega

variable [LinearOrder α]

def bst : Tree α → Prop
  | leaf => True
  | node l a r =>
    (∀ x ∈ set_tree l, x < a) ∧ (∀ x ∈ set_tree r, a < x) ∧ bst l ∧ bst r

def bst_nodes (t : Tree α) : Prop :=
  ∀ p ∈ nodes t, (∀ x ∈ set_tree p.1, x < p.2.1) ∧ (∀ x ∈ set_tree p.2.2, p.2.1 < x)

/-- Exercise 5.1. The local condition holds at every node. -/
theorem bst_nodes_iff (t : Tree α) : bst_nodes t ↔ bst t := by
  induction t with
  | leaf => simp [bst_nodes, nodes, bst]
  | node l a r il ir =>
    rw [bst, ← il, ← ir]
    simp only [bst_nodes, nodes, Set.mem_union, Set.mem_singleton_iff, or_imp,
      forall_and, forall_eq, and_assoc]
    tauto

/-! ## 5.1–5.2 The set interface and unbalanced implementation -/

structure SetOps (α σ : Type*) where
  empty : σ
  insert : α → σ → σ
  delete : α → σ → σ
  isin : σ → α → Bool

def cmp (x y : α) : Ordering := if x < y then .lt else if x = y then .eq else .gt

def isin : Tree α → α → Bool
  | leaf, _ => false
  | node l a r, x =>
    match cmp x a with
    | .lt => isin l x
    | .eq => true
    | .gt => isin r x

def insert (x : α) : Tree α → Tree α
  | leaf => node leaf x leaf
  | node l a r =>
    match cmp x a with
    | .lt => node (insert x l) a r
    | .eq => node l a r
    | .gt => node l a (insert x r)

/-- Parameterizing the equal-key case factors the two deletion algorithms. -/
def removeUsing (combine : Tree α → Tree α → Tree α) (x : α) : Tree α → Tree α
  | leaf => leaf
  | node l a r =>
    match cmp x a with
    | .lt => node (removeUsing combine x l) a r
    | .eq => combine l r
    | .gt => node l a (removeUsing combine x r)

def delete (x : α) := removeUsing (α := α) replaceRoot x
def delete2 (x : α) := removeUsing (α := α) join x

def operations : SetOps α (Tree α) := ⟨empty, insert, delete, isin⟩

omit [LinearOrder α] in
theorem height_replace (l r : Tree α) :
    height (replaceRoot l r) ≤ max (height l) (height r) + 1 := by
  unfold replaceRoot
  split
  · omega
  · rename_i m r' h
    have := height_split_min h
    rw [height]
    omega

theorem height_removeUsing {f : Tree α → Tree α → Tree α}
    (hf : ∀ l r, height (f l r) ≤ max (height l) (height r) + 1) (x : α) (t : Tree α) :
    height (removeUsing f x t) ≤ height t := by
  induction t with
  | leaf => exact le_rfl
  | node l a r il ir =>
    rw [removeUsing, height]
    cases cmp x a
    · rw [height]; omega
    · exact hf l r
    · rw [height]; omega

theorem height_delete (x : α) (t : Tree α) : height (delete x t) ≤ height t :=
  height_removeUsing height_replace x t

theorem height_delete2 (x : α) (t : Tree α) : height (delete2 x t) ≤ height t :=
  height_removeUsing height_join x t

/-! ## 5.3 Direct verification of the set laws (Exercise 5.3) -/

omit [LinearOrder α] in
theorem set_empty : set_tree (empty : Tree α) = ∅ := rfl
theorem bst_empty : bst (empty : Tree α) := trivial

theorem isin_iff {t : Tree α} (ht : bst t) (x : α) : isin t x = true ↔ x ∈ set_tree t := by
  induction t with
  | leaf => simp [isin, set_tree]
  | node l a r il ir =>
    obtain ⟨hl, hr, bl, br⟩ := ht
    rcases lt_trichotomy x a with hx | rfl | hx
    · have hxr : x ∉ set_tree r := fun h => (hr x h).not_gt hx
      simp [isin, cmp, hx, ne_of_lt hx, il bl, set_tree, hxr]
    · simp [isin, cmp, set_tree]
    · have hxl : x ∉ set_tree l := fun h => (hl x h).not_gt hx
      simp [isin, cmp, hx.not_gt, ne_of_gt hx, ir br, set_tree, hxl]

theorem set_insert (x : α) (t : Tree α) :
    set_tree (insert x t) = set_tree t ∪ {x} := by
  induction t with
  | leaf => simp [insert, set_tree]
  | node l a r il ir =>
    ext y
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp only [insert, cmp, if_pos hx, set_tree, il, Set.mem_union]; tauto
    · simp [insert, cmp, set_tree]
    · simp only [insert, cmp, if_neg hx.not_gt, if_neg (ne_of_gt hx), set_tree, ir]
      simp only [Set.mem_union]; tauto

theorem bst_insert {t : Tree α} (ht : bst t) (x : α) : bst (insert x t) := by
  induction t with
  | leaf => simp [insert, bst, set_tree]
  | node l a r il ir =>
    obtain ⟨hl, hr, bl, br⟩ := ht
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp only [insert, cmp, if_pos hx, bst, set_insert]
      exact ⟨fun y h => h.elim (hl y) (fun e => (show y = x from e).symm ▸ hx),
        hr, il bl, br⟩
    · simpa [insert, cmp, bst] using
        (show bst (node l x r) from ⟨hl,hr,bl,br⟩)
    · simp only [insert, cmp, if_neg hx.not_gt, if_neg (ne_of_gt hx), bst, set_insert]
      exact ⟨hl, fun y h => h.elim (hr y) (fun e => (show y = x from e).symm ▸ hx),
        bl, ir br⟩

theorem split_spec {t u : Tree α} {x : α} (ht : bst t) (h : split_min t = some (x, u)) :
    set_tree t = {x} ∪ set_tree u ∧ bst u ∧ ∀ y ∈ set_tree u, x < y := by
  induction t generalizing u with
  | leaf => contradiction
  | node l a r ih _ =>
    obtain ⟨hl, hr, bl, br⟩ := ht
    rw [split_min] at h
    split at h
    · rename_i hn
      cases h
      rw [split_none.mp hn]
      exact ⟨by simp [set_tree], br, hr⟩
    · rename_i y v he
      cases h
      obtain ⟨hs, bv, hv⟩ := ih bl he
      rw [hs] at hl
      have hx := hl x (.inl rfl)
      refine ⟨by simp only [set_tree, hs, Set.union_assoc], ?_, ?_⟩
      · exact ⟨fun z hz => hl z (.inr hz), hr, bv, br⟩
      · intro z hz
        rcases hz with (hz | hz) | hz
        · exact hv z hz
        · exact (show z = a from hz).symm ▸ hx
        · exact lt_trans hx (hr z hz)

theorem replace_spec {l r : Tree α} {a : α} (ht : bst (node l a r)) :
    set_tree (replaceRoot l r) = set_tree l ∪ set_tree r ∧ bst (replaceRoot l r) := by
  obtain ⟨hl, hr, bl, br⟩ := ht
  unfold replaceRoot
  split
  · rename_i h
    simp [split_none.mp h, set_tree, bl]
  · rename_i m u he
    obtain ⟨hs, bu, hu⟩ := split_spec br he
    rw [hs] at hr
    exact ⟨by simp only [set_tree, hs, Set.union_assoc],
      fun y hy => lt_trans (hl y hy) (hr m (.inl rfl)), hu, bl, bu⟩

theorem delete_spec {t : Tree α} (ht : bst t) (x : α) :
    set_tree (delete x t) = set_tree t \ {x} ∧ bst (delete x t) := by
  unfold delete
  induction t with
  | leaf => simp [removeUsing, set_tree, bst]
  | node l a r il ir =>
    have hrep := replace_spec ht
    obtain ⟨hl, hr, bl, br⟩ := ht
    obtain ⟨sl, bdl⟩ := il bl
    obtain ⟨sr, bdr⟩ := ir br
    rcases lt_trichotomy x a with hx | rfl | hx
    · have hxr : x ∉ set_tree r := fun h => (hr x h).not_gt hx
      simp only [removeUsing, cmp, if_pos hx]
      constructor
      · ext y
        simp only [set_tree, sl, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff]
        by_cases hy : y = x
        · simp [hy, hxr, hx.ne]
        · simp [hy]
      · refine ⟨?_, hr, bdl, br⟩
        rw [sl]
        exact fun y hy => hl y hy.1
    · have hxl : x ∉ set_tree l := fun h => (hl x h).false
      have hxr : x ∉ set_tree r := fun h => (hr x h).false
      simp only [removeUsing, cmp, lt_self_iff_false, if_false, if_true]
      refine ⟨?_, hrep.2⟩
      ext y
      rw [hrep.1]
      by_cases hy : y = x
      · simp [hy, hxl, hxr]
      · simp [set_tree, hy]
    · have hxl : x ∉ set_tree l := fun h => (hl x h).not_gt hx
      simp only [removeUsing, cmp, if_neg hx.not_gt, if_neg (ne_of_gt hx)]
      constructor
      · ext y
        simp only [set_tree, sr, Set.mem_union, Set.mem_diff, Set.mem_singleton_iff]
        by_cases hy : y = x
        · simp [hy, hxl, hx.ne']
        · simp [hy]
      · refine ⟨hl, ?_, bl, bdr⟩
        rw [sr]
        exact fun y hy => hr y hy.1

theorem set_delete {t : Tree α} (ht : bst t) (x : α) :
    set_tree (delete x t) = set_tree t \ {x} := (delete_spec ht x).1

theorem bst_delete {t : Tree α} (ht : bst t) (x : α) : bst (delete x t) :=
  (delete_spec ht x).2

/-! ## 5.4 Sorted list specification and rewriting rules -/

/-- Strict sortedness excludes duplicate keys. -/
abbrev sorted (xs : List α) := xs.Pairwise (· < ·)

def ins_list (x : α) : List α → List α
  | [] => [x]
  | a :: xs => if x < a then x :: a :: xs else if x = a then a :: xs else a :: ins_list x xs

def del_list (x : α) (xs : List α) := xs.erase x

variable {x a : α} {xs ys : List α}

/-- (5.7) -/
theorem sorted_cons : sorted (x :: xs) ↔ (∀ y ∈ xs, x < y) ∧ sorted xs :=
  List.pairwise_cons

/-- (5.8) -/
theorem sorted_snoc : sorted (xs ++ [x]) ↔ sorted xs ∧ (∀ y ∈ xs, y < x) := by
  simp [sorted, List.pairwise_append]

/-- (5.1) -/
theorem sorted_split : sorted (xs ++ a :: ys) ↔ sorted (xs ++ [a]) ∧ sorted (a :: ys) := by
  rw [sorted_snoc, sorted, List.pairwise_append]
  constructor
  · rintro ⟨h, g, k⟩
    exact ⟨⟨h, fun y hy => k y hy a (by simp)⟩, g⟩
  · rintro ⟨⟨h, k⟩, g⟩
    refine ⟨h, g, fun y hy z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact k y hy
    · exact lt_trans (k y hy) ((sorted_cons.mp g).1 z hz)

/-- (5.2) -/
theorem sorted_between :
    sorted (x :: (xs ++ a :: ys)) ↔
      sorted (x :: xs) ∧ x < a ∧ sorted (xs ++ [a]) ∧ sorted (a :: ys) := by
  change sorted ((x :: xs) ++ a :: ys) ↔ _
  rw [sorted_split, sorted_snoc, sorted_snoc, List.forall_mem_cons]
  have h : sorted (x :: xs) → sorted xs := fun h => (sorted_cons.mp h).2
  tauto

/-- (5.3) -/
theorem sorted_tail (h : sorted (x :: xs)) : sorted xs := (sorted_cons.mp h).2

/-- (5.4) -/
theorem sorted_init (h : sorted (xs ++ [a])) : sorted xs := (sorted_snoc.mp h).1

theorem sorted_adjacent :
    sorted (x :: a :: xs) ↔ x < a ∧ sorted (a :: xs) := by
  rw [sorted_cons, List.forall_mem_cons]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h =>
    ⟨⟨h.1, fun z hz => lt_trans h.1 ((sorted_cons.mp h.2).1 z hz)⟩, h.2⟩⟩

theorem bst_iff_sorted (t : Tree α) : bst t ↔ sorted (inorder t) := by
  induction t with
  | leaf => simp [bst, sorted, inorder]
  | node l a r il ir =>
    rw [bst, inorder, sorted_split, sorted_snoc, sorted_cons, il, ir]
    simp only [mem_inorder]
    tauto

/-- (5.5) -/
theorem ins_list_split (x : α) (h : sorted (xs ++ [a])) (ys : List α) :
    ins_list x (xs ++ a :: ys) =
      if x < a then ins_list x xs ++ a :: ys else xs ++ ins_list x (a :: ys) := by
  induction xs with
  | nil => by_cases hx : x < a <;> simp [ins_list, hx]
  | cons y xs ih =>
    have hy := (sorted_snoc.mp h).2 y (by simp)
    specialize ih (sorted_tail h)
    rcases lt_trichotomy x y with hx | rfl | hx
    · simp [ins_list, hx, lt_trans hx hy]
    · simp [ins_list, hy]
    · simp only [List.cons_append, ins_list, if_neg hx.not_gt, if_neg hx.ne']
      rw [ih]
      by_cases hp : x < a <;> simp [hp, ins_list]

/-- (5.6) -/
theorem del_list_split (x : α) (h : sorted (xs ++ a :: ys)) :
    del_list x (xs ++ a :: ys) =
      if x < a then del_list x xs ++ a :: ys else xs ++ del_list x (a :: ys) := by
  obtain ⟨hl, hr⟩ := sorted_split.mp h
  unfold del_list
  by_cases hx : x < a
  · rw [if_pos hx]
    by_cases hm : x ∈ xs
    · exact List.erase_append_left _ hm
    · have hnot : x ∉ a :: ys := by
        simp [hx.ne, show x ∉ ys from fun hy => hx.not_gt ((sorted_cons.mp hr).1 x hy)]
      rw [List.erase_append_right _ hm, List.erase_of_not_mem hm,
        List.erase_of_not_mem hnot]
  · rw [if_neg hx]
    exact List.erase_append_right _ (fun hm => hx ((sorted_snoc.mp hl).2 x hm))

theorem mem_ins_list (x y : α) (xs : List α) :
    y ∈ ins_list x xs ↔ y ∈ xs ∨ y = x := by
  induction xs with
  | nil => simp [ins_list]
  | cons a xs ih =>
    rcases lt_trichotomy x a with h | rfl | h
    · simp [ins_list, h, or_comm]
    · simp [ins_list]; tauto
    · simp [ins_list, h.not_gt, h.ne', ih, or_assoc]

theorem sorted_ins_list (x : α) (h : sorted xs) : sorted (ins_list x xs) := by
  induction xs with
  | nil => exact List.pairwise_singleton _ _
  | cons a xs ih =>
    rcases lt_trichotomy x a with hx | rfl | hx
    · rw [ins_list, if_pos hx]
      exact sorted_adjacent.mpr ⟨hx, h⟩
    · simpa [ins_list] using h
    · rw [ins_list, if_neg hx.not_gt, if_neg hx.ne']
      obtain ⟨ha, hs⟩ := sorted_cons.mp h
      refine sorted_cons.mpr ⟨fun y hy => ?_, ih hs⟩
      rcases (mem_ins_list x y xs).mp hy with hy | rfl
      · exact ha y hy
      · exact hx

theorem mem_del_list (x y : α) (h : sorted xs) :
    y ∈ del_list x xs ↔ y ∈ xs ∧ y ≠ x := by
  rw [del_list, h.nodup.mem_erase_iff, and_comm]

theorem sorted_del_list (x : α) (h : sorted xs) : sorted (del_list x xs) :=
  h.sublist List.erase_sublist

omit [LinearOrder α] in
theorem inorder_split_min {t u : Tree α} {x : α} (h : split_min t = some (x, u)) :
    inorder t = x :: inorder u := by
  induction t generalizing u with
  | leaf => contradiction
  | node l a r ih _ =>
    rw [split_min] at h
    split at h
    · rename_i he
      cases h
      rw [split_none.mp he]
      rfl
    · rename_i y v he
      cases h
      simp [inorder, ih he]

omit [LinearOrder α] in
theorem inorder_replaceRoot (l r : Tree α) :
    inorder (replaceRoot l r) = inorder l ++ inorder r := by
  unfold replaceRoot
  split
  · rename_i h
    simp [split_none.mp h, inorder]
  · rename_i b u h
    rw [inorder, inorder_split_min h]

omit [LinearOrder α] in
theorem inorder_empty : inorder (empty : Tree α) = [] := rfl

theorem inorder_insert {t : Tree α} (h : sorted (inorder t)) (x : α) :
    inorder (insert x t) = ins_list x (inorder t) := by
  induction t with
  | leaf => rfl
  | node l a r il ir =>
    rw [inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    rw [insert, inorder, ins_list_split x hl]
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [cmp, hx, inorder, il (sorted_init hl)]
    · simp [cmp, inorder, ins_list]
    · simp [cmp, hx.not_gt, hx.ne', inorder, ins_list, ir (sorted_tail hr)]

theorem inorder_removeUsing {f : Tree α → Tree α → Tree α}
    (hf : ∀ l r, inorder (f l r) = inorder l ++ inorder r)
    {t : Tree α} (h : sorted (inorder t)) (x : α) :
    inorder (removeUsing f x t) = del_list x (inorder t) := by
  induction t with
  | leaf => rfl
  | node l a r il ir =>
    rw [inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    rw [removeUsing, inorder, del_list_split x h]
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [cmp, hx, inorder, il (sorted_init hl)]
    · simp [cmp, hf, del_list]
    · simp [cmp, hx.not_gt, hx.ne', hx.ne, inorder, ir (sorted_tail hr), del_list]

theorem inorder_delete {t : Tree α} (h : sorted (inorder t)) (x : α) :
    inorder (delete x t) = del_list x (inorder t) :=
  inorder_removeUsing inorder_replaceRoot h x

theorem inorder_delete2 {t : Tree α} (h : sorted (inorder t)) (x : α) :
    inorder (delete2 x t) = del_list x (inorder t) :=
  inorder_removeUsing inorder_join h x

theorem bst_delete2 {t : Tree α} (h : bst t) (x : α) : bst (delete2 x t) := by
  have hs := (bst_iff_sorted t).mp h
  rw [bst_iff_sorted, inorder_delete2 hs]
  exact sorted_del_list _ hs

theorem set_delete2 {t : Tree α} (h : bst t) (x : α) :
    set_tree (delete2 x t) = set_tree t \ {x} := by
  have hs := (bst_iff_sorted t).mp h
  ext y
  rw [← mem_inorder, inorder_delete2 hs, mem_del_list _ _ hs, mem_inorder]
  rfl

/-! ## 5.5 Interval trees -/

def strip (t : Tree (α × β)) : Tree α := map_tree Prod.fst t

omit [LinearOrder α] in
@[simp] theorem strip_leaf : strip (leaf : Tree (α × β)) = leaf := rfl
omit [LinearOrder α] in
@[simp] theorem strip_node (l r : Tree (α × β)) (p : α × β) :
    strip (node l p r) = node (strip l) p.1 (strip r) := rfl

def isinAug : Tree (α × β) → α → Bool
  | leaf, _ => false
  | node l p r, x =>
    match cmp x p.1 with
    | .lt => isinAug l x
    | .eq => true
    | .gt => isinAug r x

theorem isinAug_eq (t : Tree (α × β)) (x : α) : isinAug t x = isin (strip t) x := by
  induction t with
  | leaf => rfl
  | node l p r il ir => simp only [isinAug, strip_node, isin, il, ir]

namespace Interval

/-- Only nonempty closed intervals are representable. Lex orders the two endpoints. -/
abbrev Ivl (α : Type*) [LinearOrder α] :=
  {p : α ×ₗ α // (ofLex p).1 ≤ (ofLex p).2}

def low (x : Ivl α) := (ofLex x.val).1
def high (x : Ivl α) := (ofLex x.val).2

theorem low_le_high (x : Ivl α) : low x ≤ high x := x.property

theorem interval_lt (x y : Ivl α) :
    x < y ↔ low x < low y ∨ low x = low y ∧ high x < high y :=
  Prod.Lex.lt_iff (x := x.val) (y := y.val)

theorem interval_le (x y : Ivl α) :
    x ≤ y ↔ low x < low y ∨ low x = low y ∧ high x ≤ high y :=
  Prod.Lex.le_iff (x := x.val) (y := y.val)

theorem low_mono {x y : Ivl α} (h : x < y) : low x ≤ low y := by
  rcases (interval_lt x y).mp h with h | h
  · exact h.le
  · exact h.1.le

def overlap (x y : Ivl α) : Prop := low y ≤ high x ∧ low x ≤ high y
instance (x y : Ivl α) : Decidable (overlap x y) := by unfold overlap; infer_instance

theorem overlap_iff (x y : Ivl α) :
    overlap x y ↔ (Set.Icc (low x) (high x) ∩ Set.Icc (low y) (high y)).Nonempty := by
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨max (low x) (low y), ⟨le_max_left _ _, max_le (low_le_high x) hl⟩,
      le_max_right _ _, max_le hr (low_le_high y)⟩
  · rintro ⟨z, ⟨hxl, hxh⟩, hyl, hyh⟩
    exact ⟨le_trans hyl hxh, le_trans hxl hyh⟩

def has_overlap (s : Set (Ivl α)) (x : Ivl α) := ∃ y ∈ s, overlap y x

abbrev ITree (α : Type*) [LinearOrder α] := Tree (Ivl α × α)

def keys (t : ITree α) := set_tree (strip t)
def elems (t : ITree α) := inorder (strip t)

def max3 (x : Ivl α) (m n : α) : α := max (high x) (max m n)

variable [OrderBot α]

def max_hi : ITree α → α
  | leaf => ⊥
  | node _ p _ => p.2

def inv_max_hi : ITree α → Prop
  | leaf => True
  | node l p r =>
    p.2 = max3 p.1 (max_hi l) (max_hi r) ∧ inv_max_hi l ∧ inv_max_hi r

def invar (t : ITree α) := inv_max_hi t ∧ sorted (elems t)

omit [OrderBot α] in
theorem keys_node (l r : ITree α) (p : Ivl α × α) :
    keys (node l p r) = keys l ∪ {p.1} ∪ keys r := rfl

/-- Lemma 5.1. The cached endpoint bounds every high endpoint. -/
theorem high_le_max {t : ITree α} (ht : inv_max_hi t) {x : Ivl α} (hx : x ∈ keys t) :
    high x ≤ max_hi t := by
  induction t with
  | leaf => contradiction
  | node l p r il ir =>
    obtain ⟨he, hl, hr⟩ := ht
    rw [max_hi, he, max3]
    rw [keys_node] at hx
    rcases hx with (hx | hx) | hx
    · exact le_max_of_le_right (le_max_of_le_left (il hl hx))
    · rw [show x = p.1 from hx]
      exact le_max_left _ _
    · exact le_max_of_le_right (le_max_of_le_right (ir hr hx))

/-- Lemma 5.2. The upper bound is attained in every nonempty tree. -/
theorem max_attained {t : ITree α} (ht : inv_max_hi t) (hn : t ≠ leaf) :
    ∃ x ∈ keys t, high x = max_hi t := by
  induction t with
  | leaf => contradiction
  | node l p r il ir =>
    obtain ⟨he, hl, hr⟩ := ht
    rw [keys_node, max_hi, he, max3]
    by_cases h : max (max_hi l) (max_hi r) ≤ high p.1
    · exact ⟨p.1, .inl (.inr rfl), (max_eq_left h).symm⟩
    have hh := lt_of_not_ge h
    rw [max_eq_right hh.le]
    by_cases h' : max_hi r ≤ max_hi l
    · rw [max_eq_left h'] at hh ⊢
      have hn : l ≠ leaf := by
        rintro rfl
        exact (not_lt_of_ge bot_le) hh
      obtain ⟨x, hx, hxe⟩ := il hl hn
      exact ⟨x, .inl (.inl hx), hxe⟩
    · rw [max_eq_right (le_of_not_ge h')] at hh ⊢
      have hn : r ≠ leaf := by
        rintro rfl
        exact (not_lt_of_ge bot_le) hh
      obtain ⟨x, hx, hxe⟩ := ir hr hn
      exact ⟨x, .inr hx, hxe⟩

/-- The only constructor used when rebuilding a path. -/
def mk (l : ITree α) (x : Ivl α) (r : ITree α) : ITree α :=
  node l (x, max3 x (max_hi l) (max_hi r)) r

theorem mk_inv {l r : ITree α} (x : Ivl α) (hl : inv_max_hi l) (hr : inv_max_hi r) :
    inv_max_hi (mk l x r) := ⟨rfl, hl, hr⟩

theorem strip_mk (l r : ITree α) (x : Ivl α) :
    strip (mk l x r) = node (strip l) x (strip r) := rfl

def insert (x : Ivl α) : ITree α → ITree α
  | leaf => mk leaf x leaf
  | node l p r =>
    match cmp x p.1 with
    | .lt => mk (insert x l) p.1 r
    | .eq => node l p r
    | .gt => mk l p.1 (insert x r)

def split_min : ITree α → Option (Ivl α × ITree α)
  | leaf => none
  | node l p r =>
    match split_min l with
    | none => some (p.1, r)
    | some (y, l') => some (y, mk l' p.1 r)

def delete (x : Ivl α) : ITree α → ITree α
  | leaf => leaf
  | node l p r =>
    match cmp x p.1 with
    | .lt => mk (delete x l) p.1 r
    | .eq =>
      match split_min r with
      | none => l
      | some (y, r') => mk l y r'
    | .gt => mk l p.1 (delete x r)

theorem strip_insert (x : Ivl α) (t : ITree α) :
    strip (insert x t) = BinarySearchTrees.insert x (strip t) := by
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    rw [insert, strip_node, BinarySearchTrees.insert]
    cases cmp x p.1 <;> simp only [strip_mk, strip_node, il, ir]

theorem strip_split_min (t : ITree α) :
    BinarySearchTrees.split_min (strip t) =
      (split_min t).map (fun q => (q.1, strip q.2)) := by
  induction t with
  | leaf => rfl
  | node l p r il _ =>
    rw [strip_node, BinarySearchTrees.split_min, split_min, il]
    cases split_min l <;> rfl

theorem strip_delete (x : Ivl α) (t : ITree α) :
    strip (delete x t) = BinarySearchTrees.delete x (strip t) := by
  unfold BinarySearchTrees.delete
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    rw [delete, strip_node, removeUsing]
    cases cmp x p.1 with
    | lt => exact congrArg (fun t => node t p.1 (strip r)) il
    | gt => exact congrArg (fun t => node (strip l) p.1 t) ir
    | eq =>
      simp only [replaceRoot, strip_split_min]
      cases split_min r <;> rfl

theorem inv_insert {t : ITree α} (h : inv_max_hi t) (x : Ivl α) :
    inv_max_hi (insert x t) := by
  induction t with
  | leaf => exact mk_inv _ trivial trivial
  | node l p r il ir =>
    rw [insert]
    cases cmp x p.1
    · exact mk_inv _ (il h.2.1) h.2.2
    · exact h
    · exact mk_inv _ h.2.1 (ir h.2.2)

theorem inv_split {t u : ITree α} {x : Ivl α}
    (h : inv_max_hi t) (he : split_min t = some (x, u)) : inv_max_hi u := by
  induction t generalizing u with
  | leaf => contradiction
  | node l p r il _ =>
    rw [split_min] at he
    split at he
    · cases he
      exact h.2.2
    · rename_i y v hy
      cases he
      exact mk_inv _ (il h.2.1 hy) h.2.2

theorem inv_delete {t : ITree α} (h : inv_max_hi t) (x : Ivl α) :
    inv_max_hi (delete x t) := by
  induction t with
  | leaf => trivial
  | node l p r il ir =>
    rw [delete]
    cases cmp x p.1
    · exact mk_inv _ (il h.2.1) h.2.2
    · cases he : split_min r with
      | none => exact h.2.1
      | some q =>
        obtain ⟨y, u⟩ := q
        exact mk_inv _ h.2.1 (inv_split h.2.2 he)
    · exact mk_inv _ h.2.1 (ir h.2.2)

theorem elems_insert {t : ITree α} (h : sorted (elems t)) (x : Ivl α) :
    elems (insert x t) = ins_list x (elems t) := by
  rw [elems, strip_insert, inorder_insert h]
  rfl

theorem elems_delete {t : ITree α} (h : sorted (elems t)) (x : Ivl α) :
    elems (delete x t) = del_list x (elems t) := by
  rw [elems, strip_delete, inorder_delete h]
  rfl

theorem invar_empty : invar (leaf : ITree α) := ⟨trivial, List.Pairwise.nil⟩

theorem isin_spec {t : ITree α} (h : invar t) (x : Ivl α) :
    isinAug t x = true ↔ x ∈ keys t := by
  rw [isinAug_eq]
  exact isin_iff ((bst_iff_sorted _).mpr h.2) x

theorem keys_insert {t : ITree α} (x : Ivl α) :
    keys (insert x t) = keys t ∪ {x} := by
  rw [keys, strip_insert, set_insert]
  rfl

theorem keys_delete {t : ITree α} (h : invar t) (x : Ivl α) :
    keys (delete x t) = keys t \ {x} := by
  rw [keys, strip_delete, set_delete ((bst_iff_sorted _).mpr h.2)]
  rfl

theorem invar_insert {t : ITree α} (h : invar t) (x : Ivl α) :
    invar (insert x t) := by
  refine ⟨inv_insert h.1 x, ?_⟩
  rw [elems_insert h.2]
  exact sorted_ins_list _ h.2

theorem invar_delete {t : ITree α} (h : invar t) (x : Ivl α) :
    invar (delete x t) := by
  refine ⟨inv_delete h.1 x, ?_⟩
  rw [elems_delete h.2]
  exact sorted_del_list _ h.2

/-! ### 5.5.5 Pruning one subtree at every comparison -/

def search : ITree α → Ivl α → Bool
  | leaf, _ => false
  | node l p r, x =>
    if overlap x p.1 then true
    else if l ≠ leaf ∧ low x ≤ max_hi l then search l x else search r x

/-- Theorem 5.3. A successful search is equivalent to an actual overlap. -/
theorem search_correct {t : ITree α} (ht : inv_max_hi t)
    (hs : sorted (elems t)) (x : Ivl α) :
    search t x = true ↔ has_overlap (keys t) x := by
  induction t with
  | leaf => simp [search, has_overlap, keys, set_tree]
  | node l p r il ir =>
    have hb := (bst_iff_sorted (strip (node l p r))).mpr hs
    rw [strip_node, bst] at hb
    obtain ⟨hl, hr, bl, br⟩ := hb
    have cl := il ht.2.1 ((bst_iff_sorted _).mp bl)
    have cr := ir ht.2.2 ((bst_iff_sorted _).mp br)
    rw [search, keys_node]
    split
    · rename_i h
      exact iff_of_true rfl ⟨p.1, .inl (.inr rfl), h.2, h.1⟩
    rename_i h
    have hn : ¬overlap p.1 x := fun hy => h ⟨hy.2, hy.1⟩
    split
    · rename_i ha
      rw [cl]
      constructor
      · rintro ⟨y, hy, ho⟩
        exact ⟨y, .inl (.inl hy), ho⟩
      · rintro ⟨y, (hy | hy) | hy, ho⟩
        · exact ⟨y, hy, ho⟩
        · rw [show y = p.1 from hy] at ho
          contradiction
        · obtain ⟨z, hz, he⟩ := max_attained ht.2.1 ha.1
          refine ⟨z, hz, ?_, ?_⟩
          · rw [he]
            exact ha.2
          · exact le_trans (low_mono (hl z hz)) (le_trans (low_mono (hr y hy)) ho.2)
    · rename_i ha
      rw [cr]
      constructor
      · rintro ⟨y, hy, ho⟩
        exact ⟨y, .inr hy, ho⟩
      · rintro ⟨y, (hy | hy) | hy, ho⟩
        · have hnL : l ≠ leaf := by
            rintro rfl
            exact Set.notMem_empty _ hy
          exact (ha ⟨hnL, le_trans ho.1 (high_le_max ht.2.1 hy)⟩).elim
        · rw [show y = p.1 from hy] at ho
          contradiction
        · exact ⟨y, hy, ho⟩

/-- Exercise 5.4. The point query recurses directly without calling search. -/
def in_ivl (x : α) (y : Ivl α) : Prop := low y ≤ x ∧ x ≤ high y
instance (x : α) (y : Ivl α) : Decidable (in_ivl x y) := by unfold in_ivl; infer_instance

def search1 : ITree α → α → Bool
  | leaf, _ => false
  | node l p r, x =>
    if in_ivl x p.1 then true
    else if l ≠ leaf ∧ x ≤ max_hi l then search1 l x else search1 r x

def point (x : α) : Ivl α := ⟨toLex (x, x), le_rfl⟩

theorem point_search (t : ITree α) (x : α) : search1 t x = search t (point x) := by
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    rw [search1, search, il, ir]
    rfl

theorem search1_correct {t : ITree α} (ht : inv_max_hi t) (hb : bst (strip t)) (x : α) :
    search1 t x = true ↔ ∃ y ∈ keys t, in_ivl x y := by
  rw [point_search, search_correct ht ((bst_iff_sorted _).mp hb)]
  simp only [has_overlap, overlap, in_ivl, show low (point x) = x from rfl,
    show high (point x) = x from rfl, and_comm]

end Interval
end FunctionalAlgorithms.BinarySearchTrees
