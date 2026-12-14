import AVL
import BinarySearchTrees
import AbstractDataTypes

/-!
# Chapter 9. Functional correctness of AVL sets

The inorder proofs are independent of the balance proofs. Each implementation
refines the ordered list operations of Chapter 5. Combining the two invariants
gives the set contract from Figure 6.1 for height caches, explicit balance
factors, and the four-constructor encoding of Exercise 9.7.
-/

namespace FunctionalAlgorithms.AVL

open BinaryTrees (aug_inorder aug_inorder_eq_inorder mem_inorder)
open BinarySearchTrees (sorted sorted_split sorted_init sorted_tail
  ins_list del_list ins_list_split del_list_split sorted_ins_list sorted_del_list
  mem_ins_list mem_del_list isinAug isinAug_eq isin_iff bst_iff_sorted)
open AbstractDataTypes (Model SetOps SetSpec)

variable {α β S : Type*}

/-! ## Shared set contract -/

def orderedModel [LinearOrder α] (read : S → List α) (balanced : S → Prop) :
    Model S (Set α) :=
  ⟨fun t => {x | x ∈ read t}, fun t => balanced t ∧ sorted (read t)⟩

theorem ordered_set [LinearOrder α] (ops : SetOps α S)
    (read : S → List α) (balanced : S → Prop)
    (empty_ok : balanced ops.empty) (read_empty : read ops.empty = [])
    (ins_ok : ∀ x t, balanced t → balanced (ops.insert x t))
    (del_ok : ∀ x t, balanced t → balanced (ops.delete x t))
    (read_ins : ∀ x t, sorted (read t) → read (ops.insert x t) = ins_list x (read t))
    (read_del : ∀ x t, sorted (read t) → read (ops.delete x t) = del_list x (read t))
    (search : ∀ t x, sorted (read t) → (ops.isin t x = true ↔ x ∈ read t)) :
    SetSpec ops (orderedModel read balanced) where
  empty_inv := ⟨empty_ok, by rw [read_empty]; exact List.Pairwise.nil⟩
  empty := by ext; simp [orderedModel, read_empty]
  insert_inv x t ht := by
    refine ⟨ins_ok x t ht.1, ?_⟩
    rw [read_ins x t ht.2]
    exact sorted_ins_list x ht.2
  insert x t ht := by
    ext y
    change y ∈ read (ops.insert x t) ↔ y ∈ read t ∨ y = x
    rw [read_ins x t ht.2, mem_ins_list]
  delete_inv x t ht := by
    refine ⟨del_ok x t ht.1, ?_⟩
    rw [read_del x t ht.2]
    exact sorted_del_list x ht.2
  delete x t ht := by
    ext y
    change y ∈ read (ops.delete x t) ↔ y ∈ read t ∧ y ≠ x
    rw [read_del x t ht.2, mem_del_list x y ht.2]
  isin t x ht := search t x ht.2

theorem isin_spec [LinearOrder α] (t : BinaryTrees.Tree (α × β)) (x : α)
    (h : sorted (aug_inorder t)) : isinAug t x = true ↔ x ∈ aug_inorder t := by
  rw [aug_inorder_eq_inorder] at h
  rw [isinAug_eq, aug_inorder_eq_inorder, mem_inorder]
  exact isin_iff ((bst_iff_sorted _).mpr h) x

/-- A rightmost split records the last key and the prefix of the inorder list. -/
def MaxSpec (xs : List α) : Option (BinaryTrees.Tree (α × β) × α) → Prop
  | none => xs = []
  | some (t, a) => xs = aug_inorder t ++ [a]

/-! ## Cached heights, including the generalized height gap of Exercise 9.4 -/

theorem read_node (l : TreeHT α) (a : α) (r : TreeHT α) :
    aug_inorder (node l a r) = aug_inorder l ++ a :: aug_inorder r := rfl

theorem read_balL (m : ℕ) (l : TreeHT α) (a : α) (r : TreeHT α) :
    aug_inorder (balL m l a r) = aug_inorder l ++ a :: aug_inorder r := by
  unfold balL
  repeat' first | split | simp [aug_inorder, read_node]

theorem read_balR (m : ℕ) (l : TreeHT α) (a : α) (r : TreeHT α) :
    aug_inorder (balR m l a r) = aug_inorder l ++ a :: aug_inorder r := by
  unfold balR
  repeat' first | split | simp [aug_inorder, read_node]

theorem read_split_max (m : ℕ) (t : TreeHT α) :
    MaxSpec (aug_inorder t) (split_max m t) := by
  induction t with
  | leaf => rfl
  | node l p r _ ir =>
    rw [split_max]
    cases he : split_max m r with
    | none =>
      rw [he] at ir
      simp only [MaxSpec] at ir
      simp [MaxSpec, aug_inorder, ir]
    | some q =>
      obtain ⟨r', b⟩ := q
      rw [he] at ir
      simp only [MaxSpec] at ir
      simp [MaxSpec, aug_inorder, ir, read_balL]

section Height
variable [LinearOrder α]

theorem read_insertM (m : ℕ) (x : α) (t : TreeHT α) (h : sorted (aug_inorder t)) :
    aug_inorder (insertM m x t) = ins_list x (aug_inorder t) := by
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    rw [aug_inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    rw [insertM, aug_inorder, ins_list_split x hl]
    rcases lt_trichotomy x p.1 with hx | rfl | hx
    · simp [hx, read_balL, il (sorted_init hl)]
    · simp [ins_list, aug_inorder]
    · simp [hx, hx.not_gt, hx.ne', read_balR, ins_list, ir (sorted_tail hr)]

theorem read_deleteM (m : ℕ) (x : α) (t : TreeHT α) (h : sorted (aug_inorder t)) :
    aug_inorder (deleteM m x t) = del_list x (aug_inorder t) := by
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    rw [aug_inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    rw [deleteM, aug_inorder, del_list_split x h]
    rcases lt_trichotomy x p.1 with hx | rfl | hx
    · simp [hx, read_balR, il (sorted_init hl)]
    · have hs := read_split_max m l
      cases he : split_max m l with
      | none =>
        rw [he] at hs
        simp only [MaxSpec] at hs
        simp [del_list, hs]
      | some q =>
        obtain ⟨l', b⟩ := q
        rw [he] at hs
        simp only [MaxSpec] at hs
        simp [del_list, hs, read_balR]
    · simp [hx, hx.not_gt, hx.ne, read_balL, ir (sorted_tail hr), del_list]

def operationsM (m : ℕ) : SetOps α (TreeHT α) :=
  ⟨.leaf, insertM m, deleteM m, isinAug⟩

theorem set_specM {m : ℕ} (hm : 1 ≤ m) :
    SetSpec (operationsM (α := α) m) (orderedModel aug_inorder (valid m)) :=
  ordered_set _ _ _ trivial rfl
    (fun x _ h => (insertM_spec hm x h).1) (fun x _ h => (deleteM_spec hm x h).1)
    (read_insertM m) (read_deleteM m) isin_spec

def operations : SetOps α (TreeHT α) := ⟨.leaf, insert, delete, isinAug⟩

theorem set_spec : SetSpec (operations (α := α)) (orderedModel aug_inorder avl) :=
  set_specM le_rfl

end Height

/-! ## Balance factors -/

namespace Factor

theorem read_rot2 (l : T α) (x : α) (t : T α) (z : α) (r : T α) :
    aug_inorder (rot2 l x t z r) =
      aug_inorder l ++ x :: (aug_inorder t ++ z :: aug_inorder r) := by
  cases t <;> simp [rot2, aug_inorder]

theorem read_balL (l : T α) (a : α) (b : Tag) (r : T α) :
    aug_inorder (balL l a b r) = aug_inorder l ++ a :: aug_inorder r := by
  unfold balL
  repeat' first | split | simp [aug_inorder, read_rot2]

theorem read_balR (l : T α) (a : α) (b : Tag) (r : T α) :
    aug_inorder (balR l a b r) = aug_inorder l ++ a :: aug_inorder r := by
  unfold balR
  repeat' first | split | simp [aug_inorder, read_rot2]

theorem read_growL (l l' : T α) (a : α) (b : Tag) (r : T α) :
    aug_inorder (growL l l' a b r) = aug_inorder l' ++ a :: aug_inorder r := by
  unfold growL
  split <;> simp [aug_inorder, read_balL]

theorem read_growR (l : T α) (a : α) (b : Tag) (r r' : T α) :
    aug_inorder (growR l a b r r') = aug_inorder l ++ a :: aug_inorder r' := by
  unfold growR
  split <;> simp [aug_inorder, read_balR]

theorem read_shrinkL (l l' : T α) (a : α) (b : Tag) (r : T α) :
    aug_inorder (shrinkL l l' a b r) = aug_inorder l' ++ a :: aug_inorder r := by
  unfold shrinkL
  split <;> simp [aug_inorder, read_balR]

theorem read_shrinkR (l : T α) (a : α) (b : Tag) (r r' : T α) :
    aug_inorder (shrinkR l a b r r') = aug_inorder l ++ a :: aug_inorder r' := by
  unfold shrinkR
  split <;> simp [aug_inorder, read_balL]

theorem read_split_max (t : T α) : MaxSpec (aug_inorder t) (split_max t) := by
  induction t with
  | leaf => rfl
  | node l p r _ ir =>
    obtain ⟨a, b⟩ := p
    rw [split_max]
    cases he : split_max r with
    | none =>
      rw [he] at ir
      simp only [MaxSpec] at ir
      simp [MaxSpec, aug_inorder, ir]
    | some q =>
      obtain ⟨r', c⟩ := q
      rw [he] at ir
      simp only [MaxSpec] at ir
      simp [MaxSpec, aug_inorder, ir, read_shrinkR]

variable [LinearOrder α]

theorem read_insert (x : α) (t : T α) (h : sorted (aug_inorder t)) :
    aug_inorder (insert x t) = ins_list x (aug_inorder t) := by
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    obtain ⟨a, b⟩ := p
    rw [aug_inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    rw [insert, aug_inorder, ins_list_split x hl]
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [hx, read_growL, il (sorted_init hl)]
    · simp [ins_list, aug_inorder]
    · simp [hx, hx.not_gt, hx.ne', read_growR, ins_list, ir (sorted_tail hr)]

theorem read_delete (x : α) (t : T α) (h : sorted (aug_inorder t)) :
    aug_inorder (delete x t) = del_list x (aug_inorder t) := by
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    obtain ⟨a, b⟩ := p
    rw [aug_inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    rw [delete, aug_inorder, del_list_split x h]
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [hx, read_shrinkL, il (sorted_init hl)]
    · have hs := read_split_max l
      cases he : split_max l with
      | none =>
        rw [he] at hs
        simp only [MaxSpec] at hs
        simp [del_list, hs]
      | some q =>
        obtain ⟨l', c⟩ := q
        rw [he] at hs
        simp only [MaxSpec] at hs
        simp [del_list, hs, read_shrinkL]
    · simp [hx, hx.not_gt, hx.ne, read_shrinkR, ir (sorted_tail hr), del_list]

def operations : SetOps α (T α) := ⟨.leaf, insert, delete, isinAug⟩

theorem set_spec : SetSpec (operations (α := α)) (orderedModel aug_inorder avl) :=
  ordered_set _ _ _ trivial rfl
    (fun x _ h => (insert_spec x h).1) (fun x _ h => (delete_spec x h).1)
    read_insert read_delete isin_spec

/-! ### Exercise 9.6. Both conversions from balance factors preserve the keys. -/

omit [LinearOrder α] in
theorem read_debal (t : T α) : aug_inorder (debal t) = aug_inorder t := by
  induction t with
  | leaf => rfl
  | node l p r il ir => simp [debal, aug_inorder, il, ir]

omit [LinearOrder α] in
theorem read_debal2 (t : T α) : aug_inorder (debal2 t) = aug_inorder t := by
  rw [debal2_eq, read_debal]

theorem debal2_simulates :
    AbstractDataTypes.Simulates (orderedModel aug_inorder avl)
      (orderedModel aug_inorder AVL.avl) (debal2 (α := α)) id := by
  intro t ht
  rw [debal2_eq]
  refine ⟨⟨debal_valid ht.1, ?_⟩, ?_⟩
  · rw [read_debal]
    exact ht.2
  · simp [orderedModel, read_debal]

/-! ## Four constructors (Exercise 9.7) -/

namespace Tree4

def keys (t : Tree4 α) := aug_inorder t.expand

/-- Search directly on the constructors. Expansion is used only in the proof. -/
def isin : Tree4 α → α → Bool
  | .leaf, _ => false
  | .left l a r, x | .even l a r, x | .right l a r, x =>
    match BinarySearchTrees.cmp x a with
    | .lt => l.isin x
    | .eq => true
    | .gt => r.isin x

theorem isin_expand (t : Tree4 α) (x : α) : t.isin x = isinAug t.expand x := by
  induction t with
  | leaf => rfl
  | left l a r il ir | even l a r il ir | right l a r il ir =>
    simp only [isin, expand, isinAug, il, ir]
    cases BinarySearchTrees.cmp x a <;> rfl

theorem isin_spec (t : Tree4 α) (x : α) (h : sorted t.keys) :
    t.isin x = true ↔ x ∈ t.keys := by
  rw [isin_expand]
  exact AVL.isin_spec t.expand x h

theorem read_add (x : α) (t : Tree4 α) (h : sorted t.keys) :
    (add x t).keys = ins_list x t.keys := by
  rw [keys, expand_add]
  exact read_insert x t.expand h

theorem read_remove (x : α) (t : Tree4 α) (h : sorted t.keys) :
    (remove x t).keys = del_list x t.keys := by
  rw [keys, expand_remove]
  exact read_delete x t.expand h

def operations : SetOps α (Tree4 α) := ⟨.leaf, add, remove, isin⟩

theorem set_spec : SetSpec (operations (α := α)) (orderedModel keys invariant) :=
  ordered_set _ _ _ trivial rfl
    (fun x _ h => (add_spec x h).1) (fun x _ h => (remove_spec x h).1)
    read_add read_remove isin_spec

end Tree4
end Factor
end FunctionalAlgorithms.AVL
