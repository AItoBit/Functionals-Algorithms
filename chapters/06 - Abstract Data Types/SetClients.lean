import AbstractDataTypes
import BinarySearchTrees

/-!
# Representation independence for the set interface

A client may run the same sequence of insertions and deletions on two
different data structures. The final membership test cannot distinguish
implementations which satisfy the laws of Figure 6.1.
-/

namespace FunctionalAlgorithms.AbstractDataTypes

variable {K S T : Type*}

inductive Edit (K : Type*) where
  | add (x : K)
  | erase (x : K)

def applyEdit (ops : SetOps K S) (s : S) : Edit K → S
  | .add x => ops.insert x s
  | .erase x => ops.delete x s

def applyAbstract (s : Set K) : Edit K → Set K
  | .add x => s ∪ {x}
  | .erase x => s \ {x}

theorem run_edits {ops : SetOps K S} {m : Model S (Set K)}
    (h : SetSpec ops m) (es : List (Edit K)) (s : S) (hs : m.valid s) :
    m.valid (es.foldl (applyEdit ops) s) ∧
    m.view (es.foldl (applyEdit ops) s) = es.foldl applyAbstract (m.view s) := by
  induction es generalizing s with
  | nil => exact ⟨hs,rfl⟩
  | cons e es ih =>
    cases e with
    | add x =>
      simpa only [List.foldl_cons, applyEdit, applyAbstract, h.insert x s hs] using
        ih _ (h.insert_inv x s hs)
    | erase x =>
      simpa only [List.foldl_cons, applyEdit, applyAbstract, h.delete x s hs] using
        ih _ (h.delete_inv x s hs)

def query (ops : SetOps K S) (es : List (Edit K)) (k : K) :=
  ops.isin (es.foldl (applyEdit ops) ops.empty) k

theorem query_spec {ops : SetOps K S} {m : Model S (Set K)}
    (h : SetSpec ops m) (es : List (Edit K)) (k : K) :
    query ops es k = true ↔ k ∈ es.foldl applyAbstract ∅ := by
  obtain ⟨hv,he⟩ := run_edits h es _ h.empty_inv
  rw [query, h.isin _ _ hv, he, h.empty]

theorem representation_independent {a : SetOps K S} {b : SetOps K T}
    {ma : Model S (Set K)} {mb : Model T (Set K)} (ha : SetSpec a ma)
    (hb : SetSpec b mb) (es : List (Edit K)) (k : K) :
    query a es k = query b es k :=
  Bool.eq_iff_iff.mpr ((query_spec ha es k).trans (query_spec hb es k).symm)

namespace Unbalanced

open BinaryTrees
variable [LinearOrder K]

def ops : SetOps K (Tree K) :=
  ⟨BinarySearchTrees.empty, BinarySearchTrees.insert,
   BinarySearchTrees.delete, BinarySearchTrees.isin⟩

def model : Model (Tree K) (Set K) := ⟨set_tree, BinarySearchTrees.bst⟩

theorem implements_set : SetSpec (ops (K := K)) model where
  empty_inv := BinarySearchTrees.bst_empty (α := K)
  empty := BinarySearchTrees.set_empty (α := K)
  insert_inv k _ ht := BinarySearchTrees.bst_insert ht k
  insert k t _ := BinarySearchTrees.set_insert k t
  delete_inv k _ ht := BinarySearchTrees.bst_delete ht k
  delete k _ ht := BinarySearchTrees.set_delete ht k
  isin _ k ht := BinarySearchTrees.isin_iff ht k

end Unbalanced
end FunctionalAlgorithms.AbstractDataTypes
