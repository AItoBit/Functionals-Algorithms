import RedBlackTrees
import BinarySearchTrees
import AbstractDataTypes

/-!
# Chapter 8. Functional correctness of red-black sets

This supplements the balance proofs with both implementations of the set
interface in Figure 6.1. The proof factors through the ordered list laws of
Chapter 5. All rotations preserve inorder traversal even on malformed inputs.
-/

namespace FunctionalAlgorithms.RedBlackTrees
open Tree
open BinarySearchTrees (sorted sorted_split sorted_init sorted_tail sorted_snoc sorted_cons
  ins_list del_list ins_list_split del_list_split sorted_ins_list sorted_del_list
  mem_ins_list mem_del_list)
open AbstractDataTypes (Model SetOps SetSpec)

variable {α : Type*}

theorem read_baliL (l : Tree α) (a : α) (r : Tree α) :
    inorder (baliL l a r) = inorder l ++ a :: inorder r := by
  unfold baliL
  split <;> simp

theorem read_baliR (l : Tree α) (a : α) (r : Tree α) :
    inorder (baliR l a r) = inorder l ++ a :: inorder r := by
  unfold baliR
  split <;> simp

theorem read_baldL (l : Tree α) (a : α) (r : Tree α) :
    inorder (baldL l a r) = inorder l ++ a :: inorder r := by
  unfold baldL
  split <;> simp only [inorder, read_baliR, inorder_paint, List.append_assoc, List.cons_append]

theorem read_baldR (l : Tree α) (a : α) (r : Tree α) :
    inorder (baldR l a r) = inorder l ++ a :: inorder r := by
  unfold baldR
  split <;> simp only [inorder, read_baliL, inorder_paint, List.append_assoc, List.cons_append]

theorem read_fixL (t l : Tree α) (a : α) (r : Tree α) :
    inorder (fixL t l a r) = inorder l ++ a :: inorder r := by
  cases t <;> simp [fixL, read_baldL]

theorem read_fixR (l : Tree α) (a : α) (t r : Tree α) :
    inorder (fixR l a t r) = inorder l ++ a :: inorder r := by
  cases t <;> simp [fixR, read_baldR]

theorem read_split_min (d : α) (t : Tree α) (hne : t ≠ E) :
    (split_min d t).1 :: inorder (split_min d t).2 = inorder t := by
  induction t with
  | E => contradiction
  | R l a r il ir | B l a r il ir =>
    by_cases h : l = E
    · subst l; rfl
    · specialize il h
      rw [inorder, ← il, split_min]
      simp only [read_fixL, List.cons_append]
      exact h

theorem read_replaceRoot (l : Tree α) (a : α) (r : Tree α) :
    inorder (replaceRoot l a r) = inorder l ++ inorder r := by
  unfold replaceRoot
  split
  · simp
  · rename_i h
    simp only [read_fixR, read_split_min a r h]

theorem read_glueRed (u : Tree α) (a : α) (m : Tree α) (c : α) (z : Tree α) :
    inorder (glueRed u a m c z) = inorder u ++ a :: (inorder m ++ c :: inorder z) := by
  unfold glueRed
  split <;> simp

theorem read_glueBlack (p : Bool) (u : Tree α) (a : α) (m : Tree α) (c : α) (z : Tree α) :
    inorder (glueBlack p u a m c z) = inorder u ++ a :: (inorder m ++ c :: inorder z) := by
  unfold glueBlack
  split <;> cases p <;> simp [read_baldL]

theorem read_joinWith (p : Bool) (l r : Tree α) :
    inorder (joinWith p l r) = inorder l ++ inorder r := by
  induction l, r using joinWith.induct with
  | case1 => rw [joinWith]; simp
  | case2 t h =>
    rw [joinWith]
    · simp
    · exact h
  | case3 _ _ _ _ _ _ ih => rw [joinWith, read_glueRed, ih]; simp
  | case4 _ _ _ _ _ _ ih => rw [joinWith, read_glueBlack, ih]; simp
  | case5 _ _ _ _ _ _ ih | case6 _ _ _ _ _ _ ih => rw [joinWith, inorder, ih]; simp

variable [LinearOrder α]

/-- Search needs strict ordering but does not depend on the color invariant. -/
theorem isin_spec (x : α) (t : Tree α) (h : sorted (inorder t)) :
    isin x t = true ↔ x ∈ inorder t := by
  induction t with
  | E => simp [isin]
  | R l a r il ir | B l a r il ir =>
    rw [inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    specialize il (sorted_init hl)
    specialize ir (sorted_tail hr)
    rcases lt_trichotomy x a with hx | rfl | hx
    · have hnot : x ∉ inorder r := fun hv => hx.not_gt ((sorted_cons.mp hr).1 x hv)
      simp [isin, hx, hx.ne, hnot, il]
    · simp [isin]
    · have hnot : x ∉ inorder l := fun hv => hx.not_gt ((sorted_snoc.mp hl).2 x hv)
      simp [isin, hx, hx.not_gt, hx.ne', hnot, ir]

theorem read_ins (x : α) (t : Tree α) (h : sorted (inorder t)) :
    inorder (ins x t) = ins_list x (inorder t) := by
  induction t with
  | E => rfl
  | R l a r il ir | B l a r il ir =>
    rw [inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    rw [ins, inorder, ins_list_split x hl]
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [hx, read_baliL, il (sorted_init hl)]
    · simp [ins_list]
    · simp [hx, hx.not_gt, hx.ne', read_baliR, ins_list, ir (sorted_tail hr)]

theorem read_insert (x : α) (t : Tree α) (h : sorted (inorder t)) :
    inorder (insert x t) = ins_list x (inorder t) := by
  rw [insert, inorder_paint, read_ins x t h]

theorem read_delWith (combine : Tree α → α → Tree α → Tree α)
    (hc : ∀ l a r, inorder (combine l a r) = inorder l ++ inorder r)
    (x : α) (t : Tree α) (h : sorted (inorder t)) :
    inorder (delWith combine x t) = del_list x (inorder t) := by
  induction t with
  | E => rfl
  | R l a r il ir | B l a r il ir =>
    rw [inorder] at h
    obtain ⟨hl, hr⟩ := sorted_split.mp h
    rw [delWith, inorder, del_list_split x h]
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp [hx, read_fixL, il (sorted_init hl)]
    · simp [hc, del_list]
    · simp [hx, hx.not_gt, hx.ne, read_fixR, ir (sorted_tail hr), del_list]

theorem read_delete (x : α) (t : Tree α) (h : sorted (inorder t)) :
    inorder (delete x t) = del_list x (inorder t) := by
  rw [delete, inorder_paint]
  exact read_delWith _ read_replaceRoot x t h

theorem read_deleteJoin (x : α) (t : Tree α) (h : sorted (inorder t)) :
    inorder (deleteJoin x t) = del_list x (inorder t) := by
  rw [deleteJoin, inorder_paint]
  exact read_delWith (fun l _ r => join l r) (fun l _ r => read_joinWith false l r) x t h

def setModel : Model (Tree α) (Set α) :=
  ⟨fun t => {x | x ∈ inorder t}, fun t => rbt t ∧ sorted (inorder t)⟩

def operations (remove : α → Tree α → Tree α) : SetOps α (Tree α) :=
  ⟨E, insert, remove, fun t x => isin x t⟩

theorem set_spec (remove : α → Tree α → Tree α)
    (balanced : ∀ x t, rbt t → rbt (remove x t))
    (read : ∀ x t, sorted (inorder t) → inorder (remove x t) = del_list x (inorder t)) :
    SetSpec (operations remove) setModel where
  empty_inv := ⟨⟨trivial, trivial, rfl⟩, List.Pairwise.nil⟩
  empty := by ext; simp [operations, setModel]
  insert_inv x t ht := by
    refine ⟨rbt_insert x t ht.1, ?_⟩
    change sorted (inorder (insert x t))
    rw [read_insert x t ht.2]
    exact sorted_ins_list x ht.2
  insert x t ht := by
    ext y
    change y ∈ inorder (insert x t) ↔ y ∈ inorder t ∨ y = x
    rw [read_insert x t ht.2, mem_ins_list]
  delete_inv x t ht := by
    refine ⟨balanced x t ht.1, ?_⟩
    change sorted (inorder (remove x t))
    rw [read x t ht.2]
    exact sorted_del_list x ht.2
  delete x t ht := by
    ext y
    change y ∈ inorder (remove x t) ↔ y ∈ inorder t ∧ y ≠ x
    rw [read x t ht.2, mem_del_list x y ht.2]
  isin t x ht := isin_spec x t ht.2

/-- Figure 6.1, implemented via Figure 8.2. -/
theorem replacement_set : SetSpec (operations (delete (α := α))) setModel :=
  set_spec _ rbt_delete read_delete

/-- Figure 6.1, implemented via the corrected Figure 8.3. -/
theorem joining_set : SetSpec (operations (deleteJoin (α := α))) setModel :=
  set_spec _ rbt_deleteJoin read_deleteJoin

end FunctionalAlgorithms.RedBlackTrees
