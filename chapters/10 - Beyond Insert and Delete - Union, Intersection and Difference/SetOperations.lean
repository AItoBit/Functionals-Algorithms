import TwoThreeTrees
import RedBlackTrees
import BinarySearchTrees

/-!
# Chapter 10. Union, intersection and difference

*Functional Algorithms, Verified!* (April 4, 2021, pp. 113–120).
The structural invariant and ordering are kept separate. The algorithms
need one three-argument join. Keys and balance annotations may have
different types.
-/

namespace FunctionalAlgorithms.SetOperations
open FunctionalAlgorithms.BinaryTrees
open FunctionalAlgorithms.BinarySearchTrees (strip bst)
open BinaryTrees.Tree

variable {α β : Type*}

abbrev T (α β : Type*) := BinaryTrees.Tree (α × β)
def keys (t : T α β) := set_tree (strip t)

variable {l r t : T α β} {x a : α} {b : β}

@[simp] theorem keys_leaf : keys (leaf : T α β) = ∅ := rfl
@[simp] theorem mem_node : x ∈ keys (node l (a,b) r) ↔ x ∈ keys l ∨ x = a ∨ x ∈ keys r :=
  or_assoc

variable [LinearOrder α]

def BST (t : T α β) := bst (strip t)

def Around (l : T α β) (a : α) (r : T α β) :=
  (∀ x ∈ keys l, x < a) ∧ (∀ x ∈ keys r, a < x) ∧ BST l ∧ BST r

@[simp] theorem bst_leaf : BST (leaf : T α β) := trivial
theorem bst_node : BST (node l (a,b) r) ↔ Around l a r := Iff.rfl

/-- Figure 10.2. The ordering assumption only applies to the ordering conclusion. -/
structure JoinSpec (α β : Type*) [LinearOrder α] where
  join : T α β → α → T α β → T α β
  inv : T α β → Prop
  mem : ∀ {l a r x}, x ∈ keys (join l a r) ↔ x ∈ keys l ∨ x = a ∨ x ∈ keys r
  ordered : ∀ {l a r}, Around l a r → BST (join l a r)
  base : inv leaf
  build : ∀ {l r}, ∀ a, inv l → inv r → inv (join l a r)
  children : ∀ {l a b r}, inv (node l (a,b) r) → inv l ∧ inv r

namespace JoinSpec
variable (J : JoinSpec α β)

/-! ## 10.2.1 Removing a minimum and joining two trees -/

def splitMin : T α β → Option (α × T α β)
  | leaf => none
  | node l p r =>
    match splitMin l with
    | none => some (p.1, r)
    | some (m, u) => some (m, J.join u p.1 r)

def join2 (l r : T α β) :=
  match J.splitMin r with
  | none => l
  | some (m, u) => J.join l m u

theorem none_iff : J.splitMin t = none ↔ t = leaf := by
  cases t with
  | leaf => simp [splitMin]
  | node l p r => rw [splitMin]; split <;> simp

theorem splitMin_keys (he : J.splitMin t = some (a,r)) (x : α) :
    x ∈ keys t ↔ x = a ∨ x ∈ keys r := by
  induction t generalizing r with
  | leaf => contradiction
  | node l p u ih _ =>
    obtain ⟨y,c⟩ := p
    rw [splitMin] at he
    split at he
    · rename_i h
      cases he
      simp [J.none_iff.mp h]
    · rename_i m v h
      cases he
      rw [mem_node, J.mem, ih h]
      tauto

theorem splitMin_mem (he : J.splitMin t = some (a,r)) : a ∈ keys t :=
  (J.splitMin_keys he a).mpr (.inl rfl)

theorem splitMin_bst (he : J.splitMin t = some (a,r)) (ht : BST t) :
    BST r ∧ ∀ x ∈ keys r, a < x := by
  induction t generalizing r with
  | leaf => contradiction
  | node l p u ih _ =>
    obtain ⟨y,c⟩ := p
    obtain ⟨hl, hr, bl, br⟩ := bst_node.mp ht
    rw [splitMin] at he
    split at he
    · cases he; exact ⟨br, hr⟩
    · rename_i m v h
      cases he
      obtain ⟨bv, hv⟩ := ih h bl
      have ha := hl a (J.splitMin_mem h)
      refine ⟨J.ordered ⟨?_, hr, bv, br⟩, ?_⟩
      · exact fun z hz => hl z ((J.splitMin_keys h z).mpr (.inr hz))
      · intro z hz
        rcases J.mem.mp hz with hz | rfl | hz
        · exact hv z hz
        · exact ha
        · exact lt_trans ha (hr z hz)

theorem splitMin_inv (he : J.splitMin t = some (a,r)) (ht : J.inv t) : J.inv r := by
  induction t generalizing r with
  | leaf => contradiction
  | node l p u ih _ =>
    obtain ⟨y,c⟩ := p
    obtain ⟨hl, hr⟩ := J.children ht
    rw [splitMin] at he
    split at he
    · cases he; exact hr
    · rename_i m v h
      cases he
      exact J.build _ (ih h hl) hr

/-- (10.5), pointwise. -/
theorem mem_join2 : x ∈ keys (J.join2 l r) ↔ x ∈ keys l ∨ x ∈ keys r := by
  unfold join2
  split
  · rename_i h; simp [J.none_iff.mp h]
  · rename_i m u h; rw [J.mem, J.splitMin_keys h]

theorem bst_join2 (hl : BST l) (hr : BST r) (h : ∀ y ∈ keys l, ∀ z ∈ keys r, y < z) :
    BST (J.join2 l r) := by
  unfold join2
  split
  · exact hl
  · rename_i m u e
    obtain ⟨bu, hu⟩ := J.splitMin_bst e hr
    exact J.ordered ⟨fun y hy => h y hy m (J.splitMin_mem e), hu, hl, bu⟩

theorem inv_join2 (hl : J.inv l) (hr : J.inv r) : J.inv (J.join2 l r) := by
  unfold join2
  split
  · exact hl
  · rename_i m u e
    exact J.build _ hl (J.splitMin_inv e hr)

/-! ## Splitting at a key -/

structure Parts (α β : Type*) where
  lo : T α β
  found : Bool
  hi : T α β

def splitAt (x : α) : T α β → Parts α β
  | leaf => ⟨leaf, false, leaf⟩
  | node l p r =>
    match BinarySearchTrees.cmp x p.1 with
    | .lt =>
      let q := splitAt x l
      ⟨q.lo, q.found, J.join q.hi p.1 r⟩
    | .eq => ⟨l, true, r⟩
    | .gt =>
      let q := splitAt x r
      ⟨J.join l p.1 q.lo, q.found, q.hi⟩

structure SplitSpec (x : α) (t : T α β) (p : Parts α β) : Prop where
  left : ∀ y, y ∈ keys p.lo ↔ y ∈ keys t ∧ y < x
  right : ∀ y, y ∈ keys p.hi ↔ y ∈ keys t ∧ x < y
  found : p.found = true ↔ x ∈ keys t
  lower : BST p.lo
  upper : BST p.hi

/-- Equation (10.6). Splitting does not require the key to occur. -/
theorem split_spec (x : α) (ht : BST t) : SplitSpec x t (J.splitAt x t) := by
  induction t with
  | leaf =>
    rw [splitAt]
    constructor <;> simp
  | node l p r il ir =>
    obtain ⟨a, b⟩ := p
    obtain ⟨hl, hr, bl, br⟩ := bst_node.mp ht
    specialize il bl
    specialize ir br
    rcases lt_trichotomy x a with hx | rfl | hx
    · simp only [splitAt, BinarySearchTrees.cmp, if_pos hx]
      constructor
      · intro y
        rw [il.left, mem_node]
        have h : y ∈ keys r → x < y := fun hy => lt_trans hx (hr y hy)
        have g : y = a → x < y := fun he => he.symm ▸ hx
        have k : x < y → ¬y < x := fun hy => hy.not_gt
        tauto
      · intro y
        rw [J.mem, il.right, mem_node]
        have h : y ∈ keys r → x < y := fun hy => lt_trans hx (hr y hy)
        have g : y = a → x < y := fun he => he.symm ▸ hx
        have k : x < y → ¬y < x := fun hy => hy.not_gt
        tauto
      · rw [il.found, mem_node]
        simp [hx.ne, show x ∉ keys r from fun hy => hx.not_gt (hr x hy)]
      · exact il.lower
      · exact J.ordered ⟨fun y hy => hl y ((il.right y).mp hy).1, hr, il.upper, br⟩
    · simp only [splitAt, BinarySearchTrees.cmp, lt_self_iff_false, if_false, if_true]
      constructor
      · intro y
        rw [mem_node]
        have f := hl y
        have g := hr y
        have h₁ : y < x → y ≠ x := fun h => h.ne
        have h₂ : x < y → y ≠ x := fun h => h.ne'
        have h₃ : x < y → ¬y < x := fun h => h.not_gt
        tauto
      · intro y
        rw [mem_node]
        have f := hl y
        have g := hr y
        have h₁ : y < x → y ≠ x := fun h => h.ne
        have h₂ : x < y → y ≠ x := fun h => h.ne'
        have h₃ : x < y → ¬y < x := fun h => h.not_gt
        tauto
      · simp
      · exact bl
      · exact br
    · simp only [splitAt, BinarySearchTrees.cmp, if_neg hx.not_gt, if_neg hx.ne']
      constructor
      · intro y
        rw [J.mem, ir.left, mem_node]
        have h : y ∈ keys l → y < x := fun hy => lt_trans (hl y hy) hx
        have g : y = a → y < x := fun he => he.symm ▸ hx
        have k : y < x → ¬x < y := fun hy => hy.not_gt
        tauto
      · intro y
        rw [ir.right, mem_node]
        have h : y ∈ keys l → y < x := fun hy => lt_trans (hl y hy) hx
        have g : y = a → y < x := fun he => he.symm ▸ hx
        have k : y < x → ¬x < y := fun hy => hy.not_gt
        tauto
      · rw [ir.found, mem_node]
        simp [hx.ne', show x ∉ keys l from fun hy => hx.not_gt (hl x hy)]
      · exact J.ordered ⟨hl, fun y hy => hr y ((ir.left y).mp hy).1, bl, ir.lower⟩
      · exact ir.upper

theorem split_inv (x : α) (ht : J.inv t) :
    J.inv (J.splitAt x t).lo ∧ J.inv (J.splitAt x t).hi := by
  induction t with
  | leaf => exact ⟨J.base, J.base⟩
  | node l p r il ir =>
    obtain ⟨y, b⟩ := p
    obtain ⟨hl, hr⟩ := J.children ht
    specialize il hl
    specialize ir hr
    rw [splitAt]
    cases BinarySearchTrees.cmp x (y,b).1
    · exact ⟨il.1, J.build _ il.2 hr⟩
    · exact ⟨hl, hr⟩
    · exact ⟨J.build _ hl ir.1, ir.2⟩

def insert (x : α) (t : T α β) :=
  let p := J.splitAt x t
  J.join p.lo x p.hi

def delete (x : α) (t : T α β) :=
  let p := J.splitAt x t
  J.join2 p.lo p.hi

theorem split_around (x : α) (ht : BST t) :
    Around (J.splitAt x t).lo x (J.splitAt x t).hi :=
  let h := J.split_spec x ht
  ⟨fun y hy => ((h.left y).mp hy).2, fun y hy => ((h.right y).mp hy).2, h.lower, h.upper⟩

theorem around_join2 (h : Around l a r) : BST (J.join2 l r) :=
  J.bst_join2 h.2.2.1 h.2.2.2 (fun y hy z hz => lt_trans (h.1 y hy) (h.2.1 z hz))

theorem insert_spec (x : α) (ht : BST t) :
    BST (J.insert x t) ∧ keys (J.insert x t) = keys t ∪ {x} := by
  have h := J.split_spec x ht
  refine ⟨J.ordered (J.split_around x ht), ?_⟩
  ext y
  simp only [insert, J.mem, h.left, h.right, Set.mem_union, Set.mem_singleton_iff]
  rcases lt_trichotomy y x with h | h | h <;> tauto

theorem delete_spec (x : α) (ht : BST t) :
    BST (J.delete x t) ∧ keys (J.delete x t) = keys t \ {x} := by
  have h := J.split_spec x ht
  refine ⟨J.around_join2 (J.split_around x ht), ?_⟩
  ext y
  simp only [delete, J.mem_join2, h.left, h.right, Set.mem_diff, Set.mem_singleton_iff]
  rw [← and_or_left, ← ne_iff_lt_or_gt]

theorem update_inv (x : α) (ht : J.inv t) : J.inv (J.insert x t) ∧ J.inv (J.delete x t) :=
  let h := J.split_inv x ht
  ⟨J.build x h.1 h.2, J.inv_join2 h.1 h.2⟩
end JoinSpec
end FunctionalAlgorithms.SetOperations
namespace FunctionalAlgorithms.SetOperations
open FunctionalAlgorithms.BinaryTrees
open BinaryTrees.Tree
variable {α β : Type*} [LinearOrder α]
namespace JoinSpec
variable (J : JoinSpec α β)

/-! ## Figure 10.4. One recursion with four decisions about the pivot

For difference we recurse over the second input and exchange the arguments.
Exercise 10.1 instead recurses over the first input.
-/

inductive Mode where
  | either | both | rightOnly | leftOnly

def Mode.eval (m : Mode) (p q : Prop) : Prop :=
  match m with
  | .either => p ∨ q
  | .both => p ∧ q
  | .rightOnly => q ∧ ¬p
  | .leftOnly => p ∧ ¬q

theorem Mode.subset (m : Mode) {p q : Prop} (h : m.eval p q) : p ∨ q := by
  cases m <;> simp only [Mode.eval] at h <;> tauto

def Mode.keep (m : Mode) (b : Bool) : Bool :=
  match m with
  | .either => true
  | .both => b
  | .rightOnly => false
  | .leftOnly => !b

theorem Mode.keep_iff (m : Mode) (b : Bool) :
    m.keep b = true ↔ m.eval True (b = true) := by
  cases m <;> cases b <;> simp [Mode.keep, Mode.eval]

def finish (l : T α β) (a : α) (r : T α β) (take : Bool) :=
  if take then J.join l a r else J.join2 l r

theorem mem_finish (l : T α β) (a : α) (r : T α β) (take : Bool) (x : α) :
    x ∈ keys (J.finish l a r take) ↔
      x ∈ keys l ∨ (x = a ∧ take = true) ∨ x ∈ keys r := by
  cases take <;> simp [finish, J.mem_join2, J.mem]

theorem finish_bst {l r : T α β} {a : α} (ha : Around l a r) (take : Bool) :
    BST (J.finish l a r take) := by
  unfold finish
  split
  · exact J.ordered ha
  · exact J.around_join2 ha

theorem finish_inv {l r : T α β} (hl : J.inv l) (hr : J.inv r) (a : α) (take : Bool) :
    J.inv (J.finish l a r take) := by
  unfold finish
  split
  · exact J.build _ hl hr
  · exact J.inv_join2 hl hr

def combine (m : Mode) : T α β → T α β → T α β
  | leaf, t => match m with
    | .either | .rightOnly => t
    | _ => leaf
  | node l p r, leaf => match m with
    | .either | .leftOnly => node l p r
    | _ => leaf
  | node l p r, node u q v =>
    let s := J.splitAt p.1 (node u q v)
    J.finish (combine m l s.lo) p.1 (combine m r s.hi) (m.keep s.found)

variable {s t l r : T α β} {a : α}

theorem combine_inv (m : Mode) (ht : J.inv t) (hs : J.inv s) :
    J.inv (J.combine m t s) := by
  induction t generalizing s with
  | leaf => cases m <;> first | exact hs | exact J.base
  | node l p r il ir =>
    obtain ⟨a, b⟩ := p
    cases s with
    | leaf => cases m <;> first | exact ht | exact J.base
    | node u q v =>
      obtain ⟨hl, hr⟩ := J.children ht
      obtain ⟨hu, hv⟩ := J.split_inv a hs
      exact J.finish_inv (il hl hu) (ir hr hv) a _

/-- At a key on either side, all membership tests reduce to one subtree.
At the pivot, membership is exactly the keep decision. -/
theorem combine_step (m : Mode) (ha : Around l a r)
    {p : Parts α β} (hp : SplitSpec a s p) (x : α) :
    (m.eval (x ∈ keys l) (x ∈ keys p.lo) ∨ (x = a ∧ m.keep p.found = true) ∨
      m.eval (x ∈ keys r) (x ∈ keys p.hi)) ↔
      m.eval (x ∈ keys l ∨ x = a ∨ x ∈ keys r) (x ∈ keys s) := by
  rw [hp.left, hp.right, Mode.keep_iff, hp.found]
  have no : ¬m.eval False False := by cases m <;> simp [Mode.eval]
  rcases lt_trichotomy x a with h | rfl | h
  · have hr : x ∉ keys r := fun hx => h.not_gt (ha.2.1 x hx)
    simp [hr, h, h.ne, h.not_gt, no]
  · have hr : x ∉ keys r := fun hx => (ha.2.1 x hx).false
    have hl : x ∉ keys l := fun hx => (ha.1 x hx).false
    simp [hl, hr, no]
  · have hl : x ∉ keys l := fun hx => h.not_gt (ha.1 x hx)
    simp [hl, h, h.ne', h.not_gt, no]

theorem combine_correct (m : Mode) (ht : BST t) (hs : BST s) :
    BST (J.combine m t s) ∧
      ∀ x, x ∈ keys (J.combine m t s) ↔ m.eval (x ∈ keys t) (x ∈ keys s) := by
  induction t generalizing s with
  | leaf => cases m <;> simp [combine, hs, Mode.eval]
  | node l p r il ir =>
    obtain ⟨a, b⟩ := p
    cases s with
    | leaf => cases m <;> simp [combine, ht, Mode.eval]
    | node u q v =>
      have ha := bst_node.mp ht
      have hp := J.split_spec a hs
      obtain ⟨bl, el⟩ := il ha.2.2.1 hp.lower
      obtain ⟨br, er⟩ := ir ha.2.2.2 hp.upper
      rw [combine]
      dsimp only
      refine ⟨J.finish_bst ⟨?_, ?_, bl, br⟩ _, ?_⟩
      · intro x hx
        exact (m.subset ((el x).mp hx)).elim (ha.1 x) (fun h => ((hp.left x).mp h).2)
      · intro x hx
        exact (m.subset ((er x).mp hx)).elim (ha.2.1 x) (fun h => ((hp.right x).mp h).2)
      · intro x
        rw [J.mem_finish, el x, er x, mem_node]
        exact combine_step m ha hp x

def union (t s : T α β) := J.combine .either t s
def inter (t s : T α β) := J.combine .both t s
def diff (t s : T α β) := J.combine .rightOnly s t
def diff1 (t s : T α β) := J.combine .leftOnly t s

/-- The union identity only needs ordering of the tree being split. -/
theorem keys_union (t : T α β) (hs : BST s) :
    keys (J.union t s) = keys t ∪ keys s := by
  unfold union
  induction t generalizing s with
  | leaf => simp [combine]
  | node l p r il ir =>
    obtain ⟨a, b⟩ := p
    cases s with
    | leaf => simp [combine]
    | node u q v =>
      have hp := J.split_spec a hs
      ext x
      simp only [combine, Mode.keep, J.mem_finish, il hp.lower, ir hp.upper,
        Set.mem_union, mem_node, hp.left, hp.right, and_true]
      rcases lt_trichotomy x a with h | h | h <;> tauto

theorem keys_inter (ht : BST t) (hs : BST s) :
    keys (J.inter t s) = keys t ∩ keys s :=
  Set.ext ((J.combine_correct .both ht hs).2)

theorem keys_diff (ht : BST t) (hs : BST s) : keys (J.diff t s) = keys t \ keys s :=
  Set.ext ((J.combine_correct .rightOnly hs ht).2)

/-- Exercise 10.1, splitting the second tree. -/
theorem keys_diff1 (ht : BST t) (hs : BST s) : keys (J.diff1 t s) = keys t \ keys s :=
  Set.ext ((J.combine_correct .leftOnly ht hs).2)

def valid (t : T α β) := J.inv t ∧ BST t

theorem combine_valid (m : Mode) (ht : J.valid t) (hs : J.valid s) :
    J.valid (J.combine m t s) :=
  ⟨J.combine_inv m ht.1 hs.1, (J.combine_correct m ht.2 hs.2).1⟩

/-- Figure 10.1. All six laws of the extended set interface. -/
theorem set2_spec (ht : J.valid t) (hs : J.valid s) :
    J.valid (J.union t s) ∧ keys (J.union t s) = keys t ∪ keys s ∧
    J.valid (J.inter t s) ∧ keys (J.inter t s) = keys t ∩ keys s ∧
    J.valid (J.diff t s) ∧ keys (J.diff t s) = keys t \ keys s :=
  ⟨J.combine_valid .either ht hs, J.keys_union t hs.2,
    J.combine_valid .both ht hs, J.keys_inter ht.2 hs.2,
    J.combine_valid .rightOnly hs ht, J.keys_diff ht.2 hs.2⟩

end JoinSpec
end FunctionalAlgorithms.SetOperations
namespace FunctionalAlgorithms.SetOperations

/-! ## 10.3 Joining red-black trees -/

namespace RedBlack
open FunctionalAlgorithms.RedBlackTrees
open RedBlackTrees.Tree Color
variable {α : Type*}

def joinL (l : RedBlackTrees.Tree α) (x : α) : RedBlackTrees.Tree α → RedBlackTrees.Tree α
  | E => R l x E
  | R u a v =>
    if bh (R u a v) ≤ bh l then R l x (R u a v) else R (joinL l x u) a v
  | B u a v =>
    if bh (B u a v) ≤ bh l then R l x (B u a v) else baliL (joinL l x u) a v

def joinR (r : RedBlackTrees.Tree α) (x : α) : RedBlackTrees.Tree α → RedBlackTrees.Tree α
  | E => R E x r
  | R u a v =>
    if bh (R u a v) ≤ bh r then R (R u a v) x r else R u a (joinR r x v)
  | B u a v =>
    if bh (B u a v) ≤ bh r then R (B u a v) x r else baliR u a (joinR r x v)

/-- The right-spine helper takes the fixed right tree first. -/
def join (l : RedBlackTrees.Tree α) (x : α) (r : RedBlackTrees.Tree α) :=
  if bh r < bh l then paint Black (joinR r x l)
  else if bh l < bh r then paint Black (joinL l x r)
  else B l x r

theorem inorder_baliL (l : RedBlackTrees.Tree α) (a : α) (r : RedBlackTrees.Tree α) :
    inorder (baliL l a r) = inorder l ++ a :: inorder r := by
  cases l with
  | R u b v => cases u <;> cases v <;> simp [baliL]
  | _ => simp [baliL]

theorem inorder_baliR (l : RedBlackTrees.Tree α) (a : α) (r : RedBlackTrees.Tree α) :
    inorder (baliR l a r) = inorder l ++ a :: inorder r := by
  cases r with
  | R u b v => cases u <;> cases v <;> simp [baliR]
  | _ => simp [baliR]

theorem inorder_joinL (l : RedBlackTrees.Tree α) (x : α) (r : RedBlackTrees.Tree α) :
    inorder (joinL l x r) = inorder l ++ x :: inorder r := by
  induction r with
  | E => rfl
  | R u a v ih _ | B u a v ih _ =>
    rw [joinL]
    split <;> simp [inorder_baliL, ih]

theorem inorder_joinR (l : RedBlackTrees.Tree α) (x : α) (r : RedBlackTrees.Tree α) :
    inorder (joinR r x l) = inorder l ++ x :: inorder r := by
  induction l with
  | E => rfl
  | R u a v _ ih | B u a v _ ih =>
    rw [joinR]
    split <;> simp [inorder_baliR, ih]

theorem inorder_join (l : RedBlackTrees.Tree α) (x : α) (r : RedBlackTrees.Tree α) :
    inorder (join l x r) = inorder l ++ x :: inorder r := by
  unfold join
  split_ifs
  · rw [inorder_paint, inorder_joinR]
  · rw [inorder_paint, inorder_joinL]
  · rfl

def inv (t : RedBlackTrees.Tree α) := invc t ∧ invh t

def Spine (s t : RedBlackTrees.Tree α) : Prop :=
  invc2 s ∧ invh s ∧ bh s = bh t

theorem base_spine {l r : RedBlackTrees.Tree α} (x : α) (hl : inv l) (hr : inv r) (h : bh l = bh r) :
    invc2 (R l x r) ∧ invh (R l x r) :=
  ⟨by simp [invc2, hl.1, hr.1], h, hl.2, hr.2⟩

theorem joinL_ok {l r : RedBlackTrees.Tree α} (x : α) (hl : inv l) (hr : inv r) (hb : bh l ≤ bh r) :
    Spine (joinL l x r) r ∧
      (bh l ≠ bh r → color r = Black → invc (joinL l x r)) := by
  induction r with
  | E =>
    have e : bh l = bh (E : RedBlackTrees.Tree α) := Nat.eq_zero_of_le_zero hb
    have h := base_spine x hl hr e
    exact ⟨⟨h.1, h.2, e⟩, fun hn => (hn e).elim⟩
  | R u a v ih _ =>
    rw [joinL]
    split
    · rename_i h
      obtain ⟨hc, hh⟩ := base_spine x hl hr (le_antisymm hb h)
      exact ⟨⟨hc, hh, le_antisymm hb h⟩, fun hn => (hn (le_antisymm hb h)).elim⟩
    · rename_i h
      obtain ⟨⟨cu, _, hi, hv⟩, he, hu, hw⟩ := hr
      have hh : bh l < bh u := lt_of_not_ge h
      obtain ⟨⟨_, hh', hu'⟩, hc⟩ := ih ⟨hi, hu⟩ hh.le
      exact ⟨⟨by simp [invc2, hc hh.ne cu, hv], ⟨hu'.trans he, hh', hw⟩, hu'⟩,
        fun _ h => by contradiction⟩
  | B u a v ih _ =>
    rw [joinL]
    split
    · rename_i h
      obtain ⟨hc, hh⟩ := base_spine x hl hr (le_antisymm hb h)
      exact ⟨⟨hc, hh, le_antisymm hb h⟩, fun hn => (hn (le_antisymm hb h)).elim⟩
    · rename_i h
      obtain ⟨⟨hi, hv⟩, he, hu, hw⟩ := hr
      have hh : bh l < bh u + 1 := lt_of_not_ge h
      obtain ⟨⟨hc', hh', hu'⟩, _⟩ := ih ⟨hi, hu⟩ (Nat.le_of_lt_succ hh)
      obtain ⟨hc, hb', e⟩ := baliL_ok _ a _ hh' hw hc' hv (hu'.trans he)
      exact ⟨⟨invc_weak hc, hb', e.trans (congrArg Nat.succ hu')⟩, fun _ _ => hc⟩

theorem joinR_ok {l r : RedBlackTrees.Tree α} (x : α) (hl : inv l) (hr : inv r) (hb : bh r ≤ bh l) :
    Spine (joinR r x l) l ∧
      (bh r ≠ bh l → color l = Black → invc (joinR r x l)) := by
  induction l with
  | E =>
    have e : bh r = bh (E : RedBlackTrees.Tree α) := Nat.eq_zero_of_le_zero hb
    have h := base_spine x hl hr e.symm
    exact ⟨⟨h.1, h.2, rfl⟩, fun hn => (hn e).elim⟩
  | R u a v _ ih =>
    rw [joinR]
    split
    · rename_i h
      obtain ⟨hc, hh⟩ := base_spine x hl hr (le_antisymm h hb)
      exact ⟨⟨hc, hh, rfl⟩, fun hn => (hn (le_antisymm hb h)).elim⟩
    · rename_i h
      obtain ⟨⟨_, cv, hi, hv⟩, he, hu, hw⟩ := hl
      have hh : bh r < bh u := lt_of_not_ge h
      rw [he] at hh
      obtain ⟨⟨_, hh', hv'⟩, hc⟩ := ih ⟨hv, hw⟩ hh.le
      exact ⟨⟨by simp [invc2, hc hh.ne cv, hi], ⟨he.trans hv'.symm, hu, hh'⟩, rfl⟩,
        fun _ h => by contradiction⟩
  | B u a v _ ih =>
    rw [joinR]
    split
    · rename_i h
      obtain ⟨hc, hh⟩ := base_spine x hl hr (le_antisymm h hb)
      exact ⟨⟨hc, hh, rfl⟩, fun hn => (hn (le_antisymm hb h)).elim⟩
    · rename_i h
      obtain ⟨⟨hi, hv⟩, he, hu, hw⟩ := hl
      have hh : bh r < bh u + 1 := lt_of_not_ge h
      rw [he] at hh
      obtain ⟨⟨hc', hh', hv'⟩, _⟩ := ih ⟨hv, hw⟩ (Nat.le_of_lt_succ hh)
      obtain ⟨hc, hb', e⟩ := baliR_ok _ a _ hu hh' hi hc' (he.trans hv'.symm)
      exact ⟨⟨invc_weak hc, hb', e⟩, fun _ _ => hc⟩

theorem join_inv {l r : RedBlackTrees.Tree α} (x : α) (hl : inv l) (hr : inv r) :
    inv (join l x r) := by
  unfold join
  split_ifs with h h'
  · obtain ⟨⟨hc, hh, _⟩, _⟩ := joinR_ok x hl hr h.le
    have hh' := blacken hc hh
    exact ⟨hh'.1, hh'.2.1⟩
  · obtain ⟨⟨hc, hh, _⟩, _⟩ := joinL_ok x hl hr h'.le
    have hh' := blacken hc hh
    exact ⟨hh'.1, hh'.2.1⟩
  · exact ⟨⟨hl.1, hr.1⟩, le_antisymm (le_of_not_gt h) (le_of_not_gt h'), hl.2, hr.2⟩

/-- Conversion between the separate red/black constructors of Chapter 8
and the annotated trees required by the generic set interface. -/
def encode : RedBlackTrees.Tree α → T α Color
  | E => .leaf
  | R l a r => .node (encode l) (a, Red) (encode r)
  | B l a r => .node (encode l) (a, Black) (encode r)

def decode : T α Color → RedBlackTrees.Tree α
  | .leaf => E
  | .node l (a, Red) r => R (decode l) a (decode r)
  | .node l (a, Black) r => B (decode l) a (decode r)

theorem decode_encode (t : RedBlackTrees.Tree α) : decode (encode t) = t := by
  induction t <;> simp_all [encode, decode]

theorem read_encode (t : RedBlackTrees.Tree α) :
    BinaryTrees.inorder (BinarySearchTrees.strip (encode t)) = inorder t := by
  induction t <;> simp_all [encode, BinaryTrees.inorder]

theorem read_decode (t : T α Color) :
    inorder (decode t) = BinaryTrees.inorder (BinarySearchTrees.strip t) := by
  induction t with
  | leaf => rfl
  | node l p r il ir =>
    obtain ⟨a, c⟩ := p
    cases c <;> simp [decode, BinaryTrees.inorder, il, ir]

def linked (l : T α Color) (a : α) (r : T α Color) :=
  encode (join (decode l) a (decode r))

theorem linked_inorder (l : T α Color) (a : α) (r : T α Color) :
    BinaryTrees.inorder (BinarySearchTrees.strip (linked l a r)) =
      BinaryTrees.inorder (BinarySearchTrees.strip l) ++
      a :: BinaryTrees.inorder (BinarySearchTrees.strip r) := by
  rw [linked, read_encode, inorder_join, read_decode, read_decode]

def spec [LinearOrder α] : JoinSpec α Color where
  join := linked
  inv := fun t => inv (decode t)
  mem := by
    intro l a r x
    simp only [keys, ← BinaryTrees.mem_inorder, linked_inorder, List.mem_append, List.mem_cons]
  ordered := by
    intro l a r h
    have ht := bst_node (b := Black) |>.mpr h
    rw [BST, BinarySearchTrees.bst_iff_sorted, BinarySearchTrees.strip_node,
      BinaryTrees.inorder] at ht
    rw [BST, BinarySearchTrees.bst_iff_sorted, linked_inorder]
    exact ht
  base := ⟨trivial, trivial⟩
  build := by
    intro l r a hl hr
    rw [linked, decode_encode]
    exact join_inv a hl hr
  children := by
    intro l a c r ht
    cases c
    · exact ⟨⟨ht.1.2.2.1, ht.2.2.1⟩, ht.1.2.2.2, ht.2.2.2⟩
    · exact ⟨⟨ht.1.1, ht.2.2.1⟩, ht.1.2, ht.2.2.2⟩

end RedBlack
end FunctionalAlgorithms.SetOperations
namespace FunctionalAlgorithms.SetOperations

/-! ## Exercise 10.2. Joining complete 2–3 trees

An overflow contains two complete trees of the old height and a separator.
It is absorbed by a two-node and propagated by a three-node.
-/
namespace TwoThree
open FunctionalAlgorithms.TwoThreeTrees
open Tree23 UpI
variable {α : Type*}

def absorbL2 (q : UpI α) (a : α) (r : Tree23 α) :=
  match q with
  | TI t => TI (node2 t a r)
  | OF u c v => TI (node3 u c v a r)

def absorbL3 (q : UpI α) (a : α) (m : Tree23 α) (b : α) (r : Tree23 α) :=
  match q with
  | TI t => TI (node3 t a m b r)
  | OF u c v => OF (node2 u c v) a (node2 m b r)

def absorbR2 (l : Tree23 α) (a : α) (q : UpI α) :=
  match q with
  | TI t => TI (node2 l a t)
  | OF u c v => TI (node3 l a u c v)

def absorbR3 (l : Tree23 α) (a : α) (m : Tree23 α) (b : α) (q : UpI α) :=
  match q with
  | TI t => TI (node3 l a m b t)
  | OF u c v => OF (node2 l a m) b (node2 u c v)

def joinL (l : Tree23 α) (x : α) : Tree23 α → UpI α
  | leaf => OF l x leaf
  | node2 u a v =>
    if height (node2 u a v) ≤ height l then OF l x (node2 u a v)
    else absorbL2 (joinL l x u) a v
  | node3 u a m b v =>
    if height (node3 u a m b v) ≤ height l then OF l x (node3 u a m b v)
    else absorbL3 (joinL l x u) a m b v

def joinR (r : Tree23 α) (x : α) : Tree23 α → UpI α
  | leaf => OF leaf x r
  | node2 u a v =>
    if height (node2 u a v) ≤ height r then OF (node2 u a v) x r
    else absorbR2 u a (joinR r x v)
  | node3 u a m b v =>
    if height (node3 u a m b v) ≤ height r then OF (node3 u a m b v) x r
    else absorbR3 u a m b (joinR r x v)

def join (l : Tree23 α) (x : α) (r : Tree23 α) :=
  if height l ≤ height r then treeI (joinL l x r) else treeI (joinR r x l)

variable {l m r : Tree23 α} {k : ℕ}

theorem joinL_ok (x : α) (hl : complete l) (hr : AtHeight r k) (hle : height l ≤ k) :
    GoodI (joinL l x r) k := by
  induction r generalizing k with
  | leaf =>
    have h := hr.2
    exact ⟨⟨hl, le_antisymm hle (by rw [← h]; exact Nat.zero_le _)⟩, hr⟩
  | node2 u a v ih _ =>
    rw [joinL]
    split
    · rename_i h
      rw [hr.2] at h
      exact ⟨⟨hl, le_antisymm hle h⟩, hr⟩
    · rename_i h
      rw [hr.2] at h
      obtain ⟨n, rfl, hu, hv⟩ := hr.parts₂
      specialize ih hu (by omega)
      cases he : joinL l x u with
      | TI t =>
        rw [he] at ih
        exact AtHeight.node₂ ih hv a
      | OF u c v =>
        rw [he] at ih
        exact AtHeight.node₃ ih.1 ih.2 hv c a
  | node3 u a m b v ih _ _ =>
    rw [joinL]
    split
    · rename_i h
      rw [hr.2] at h
      exact ⟨⟨hl, le_antisymm hle h⟩, hr⟩
    · rename_i h
      rw [hr.2] at h
      obtain ⟨n, rfl, hu, hm, hv⟩ := hr.parts₃
      specialize ih hu (by omega)
      cases he : joinL l x u with
      | TI t =>
        rw [he] at ih
        exact AtHeight.node₃ ih hm hv a b
      | OF u c v =>
        rw [he] at ih
        exact ⟨AtHeight.node₂ ih.1 ih.2 c, hm.node₂ hv b⟩

theorem joinR_ok (x : α) (hr : complete r) (hl : AtHeight l k) (hle : height r ≤ k) :
    GoodI (joinR r x l) k := by
  induction l generalizing k with
  | leaf =>
    have h := hl.2
    exact ⟨hl, ⟨hr, le_antisymm hle (by rw [← h]; exact Nat.zero_le _)⟩⟩
  | node2 u a v _ ih =>
    rw [joinR]
    split
    · rename_i h
      rw [hl.2] at h
      exact ⟨hl, ⟨hr, le_antisymm hle h⟩⟩
    · rename_i h
      rw [hl.2] at h
      obtain ⟨n, rfl, hu, hv⟩ := hl.parts₂
      specialize ih hv (by omega)
      cases he : joinR r x v with
      | TI t =>
        rw [he] at ih
        exact hu.node₂ ih a
      | OF u c v =>
        rw [he] at ih
        exact hu.node₃ ih.1 ih.2 a c
  | node3 u a m b v _ _ ih =>
    rw [joinR]
    split
    · rename_i h
      rw [hl.2] at h
      exact ⟨hl, ⟨hr, le_antisymm hle h⟩⟩
    · rename_i h
      rw [hl.2] at h
      obtain ⟨n, rfl, hu, hm, hv⟩ := hl.parts₃
      specialize ih hv (by omega)
      cases he : joinR r x v with
      | TI t =>
        rw [he] at ih
        exact hu.node₃ hm ih a b
      | OF u c v =>
        rw [he] at ih
        exact ⟨hu.node₂ hm a, AtHeight.node₂ ih.1 ih.2 c⟩

theorem complete_treeI {q : UpI α} (hq : GoodI q k) : complete (treeI q) := by
  cases q with
  | TI t => exact hq.1
  | OF u a v => exact (AtHeight.node₂ hq.1 hq.2 a).1

theorem complete_join (x : α) (hl : complete l) (hr : complete r) :
    complete (join l x r) := by
  unfold join
  split
  · rename_i h; exact complete_treeI (joinL_ok x hl ⟨hr, rfl⟩ h)
  · rename_i h; exact complete_treeI (joinR_ok x hr ⟨hl, rfl⟩ (le_of_not_ge h))

theorem inorder_joinL (l : Tree23 α) (x : α) (r : Tree23 α) :
    inorder (treeI (joinL l x r)) = inorder l ++ x :: inorder r := by
  induction r with
  | leaf => rfl
  | node2 u a v ih _ =>
    rw [joinL]
    split
    · rfl
    · have h : ∀ q : UpI α, inorder (treeI (absorbL2 q a v)) =
          inorder (treeI q) ++ a :: inorder v := by
        intro q; cases q <;> simp [treeI, absorbL2, inorder]
      rw [h, ih]
      simp [inorder]
  | node3 u a m b v ih _ _ =>
    rw [joinL]
    split
    · rfl
    · have h : ∀ q : UpI α, inorder (treeI (absorbL3 q a m b v)) =
          inorder (treeI q) ++ a :: (inorder m ++ b :: inorder v) := by
        intro q; cases q <;> simp [treeI, absorbL3, inorder]
      rw [h, ih]
      simp [inorder]

theorem inorder_joinR (l : Tree23 α) (x : α) (r : Tree23 α) :
    inorder (treeI (joinR r x l)) = inorder l ++ x :: inorder r := by
  induction l with
  | leaf => rfl
  | node2 u a v _ ih =>
    rw [joinR]
    split
    · rfl
    · have h : ∀ q : UpI α, inorder (treeI (absorbR2 u a q)) =
          inorder u ++ a :: inorder (treeI q) := by
        intro q; cases q <;> rfl
      rw [h, ih]
      simp [inorder]
  | node3 u a m b v _ _ ih =>
    rw [joinR]
    split
    · rfl
    · have h : ∀ q : UpI α, inorder (treeI (absorbR3 u a m b q)) =
          inorder u ++ a :: (inorder m ++ b :: inorder (treeI q)) := by
        intro q; cases q <;> simp [treeI, absorbR3, inorder]
      rw [h, ih]
      simp [inorder]

theorem inorder_join (l : Tree23 α) (x : α) (r : Tree23 α) :
    inorder (join l x r) = inorder l ++ x :: inorder r := by
  unfold join
  split
  · exact inorder_joinL l x r
  · exact inorder_joinR l x r

end TwoThree
end FunctionalAlgorithms.SetOperations
