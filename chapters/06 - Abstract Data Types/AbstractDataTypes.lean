import BinaryTrees
import Mathlib.Tactic.Order
import Mathlib.Logic.Function.Basic

/-!
# Chapter 6. Abstract data types

The interface contains only operations. Correctness is a separate predicate,
so clients can reason about any representation satisfying the laws.
-/

namespace FunctionalAlgorithms.AbstractDataTypes

universe u v w
variable {K : Type u} {V : Type v} {S : Type w}

/-- §§6.1–6.2. A concrete representation need only be meaningful on valid states. -/
structure Model (T : Type*) (A : Type*) where
  view : T → A
  valid : T → Prop

def Model.plain (T : Type*) : Model T T := ⟨id, fun _ => True⟩

/-- Pack the inputs to a multi-argument operation as a product. -/
def Model.prod {X Y A B : Type*} (p : Model X A) (q : Model Y B) :
    Model (X × Y) (A × B) :=
  ⟨fun t => (p.view t.1, q.view t.2), fun t => p.valid t.1 ∧ q.valid t.2⟩

def Simulates {X Y A B : Type*} (p : Model X A) (q : Model Y B)
    (f : X → Y) (g : A → B) : Prop :=
  ∀ x, p.valid x → q.valid (f x) ∧ q.view (f x) = g (p.view x)

theorem Simulates.comp {X Y Z A B C : Type*}
    {p : Model X A} {q : Model Y B} {r : Model Z C}
    {f : X → Y} {g : A → B} {f' : Y → Z} {g' : B → C}
    (h : Simulates p q f g) (h' : Simulates q r f' g') :
    Simulates p r (f' ∘ f) (g' ∘ g) := by
  intro x hx
  obtain ⟨hy, ey⟩ := h x hx
  obtain ⟨hz, ez⟩ := h' _ hy
  exact ⟨hz, ez.trans (congrArg g' ey)⟩

structure SetOps (K S : Type*) where
  empty : S
  insert : K → S → S
  delete : K → S → S
  isin : S → K → Bool

/-- Figure 6.1. -/
structure SetSpec (s : SetOps K S) (m : Model S (Set K)) : Prop where
  empty_inv : m.valid s.empty
  empty : m.view s.empty = ∅
  insert_inv : ∀ x t, m.valid t → m.valid (s.insert x t)
  insert : ∀ x t, m.valid t → m.view (s.insert x t) = m.view t ∪ {x}
  delete_inv : ∀ x t, m.valid t → m.valid (s.delete x t)
  delete : ∀ x t, m.valid t → m.view (s.delete x t) = m.view t \ {x}
  isin : ∀ t x, m.valid t → (s.isin t x = true ↔ x ∈ m.view t)

structure MapOps (K V S : Type*) where
  empty : S
  update : K → V → S → S
  delete : K → S → S
  lookup : S → K → Option V

/-- Figure 6.2. Lookup is also the abstraction function. -/
structure MapSpec [DecidableEq K] (m : MapOps K V S) (valid : S → Prop) : Prop where
  empty_inv : valid m.empty
  empty : m.lookup m.empty = fun _ => none
  update_inv : ∀ k v t, valid t → valid (m.update k v t)
  update : ∀ k v t, valid t →
    m.lookup (m.update k v t) = Function.update (m.lookup t) k (some v)
  delete_inv : ∀ k t, valid t → valid (m.delete k t)
  delete : ∀ k t, valid t →
    m.lookup (m.delete k t) = Function.update (m.lookup t) k none

/-- Exercise 6.1. Characteristic functions give an alternative set model. -/
structure BoolSetSpec [DecidableEq K] (s : SetOps K S) (valid : S → Prop) : Prop where
  empty_inv : valid s.empty
  empty : s.isin s.empty = fun _ => false
  insert_inv : ∀ k t, valid t → valid (s.insert k t)
  insert : ∀ k t, valid t → s.isin (s.insert k t) = Function.update (s.isin t) k true
  delete_inv : ∀ k t, valid t → valid (s.delete k t)
  delete : ∀ k t, valid t → s.isin (s.delete k t) = Function.update (s.isin t) k false

theorem SetSpec.characteristic [DecidableEq K] {s : SetOps K S} {m : Model S (Set K)}
    (h : SetSpec s m) : BoolSetSpec s m.valid where
  empty_inv := h.empty_inv
  empty := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp [h.isin _ _ h.empty_inv, h.empty]
  insert_inv := h.insert_inv
  insert k t ht := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [h.isin _ _ (h.insert_inv k t ht), h.insert k t ht]
    by_cases ha : a = k <;> simp [Function.update, ha, h.isin t a ht]
  delete_inv := h.delete_inv
  delete k t ht := by
    funext a
    apply Bool.eq_iff_iff.mpr
    rw [h.isin _ _ (h.delete_inv k t ht), h.delete k t ht]
    by_cases ha : a = k <;> simp [Function.update, ha, h.isin t a ht]

theorem BoolSetSpec.asSet [DecidableEq K] {s : SetOps K S} {valid : S → Prop}
    (h : BoolSetSpec s valid) : SetSpec s ⟨fun t => {x | s.isin t x}, valid⟩ where
  empty_inv := h.empty_inv
  empty := by ext a; simp [h.empty]
  insert_inv := h.insert_inv
  insert k t ht := by
    ext a
    change valid t at ht
    by_cases ha : a = k <;> simp [h.insert k t ht, Function.update, ha]
  delete_inv := h.delete_inv
  delete k t ht := by
    ext a
    change valid t at ht
    by_cases ha : a = k <;> simp [h.delete k t ht, Function.update, ha]
  isin _ _ _ := Iff.rfl

/-- Exercise 6.2. The abstract lookup operation is evaluation at the key. -/
theorem lookup_simulation (m : MapOps K V S) (valid : S → Prop) (k : K) :
    Simulates ⟨m.lookup, valid⟩ (Model.plain (Option V))
      (fun t => m.lookup t k) (fun f => f k) := fun _ _ => ⟨trivial, rfl⟩

/-! ## Exercise 6.3. Direct refinement by unbalanced search trees -/

namespace TreeMap
open FunctionalAlgorithms.BinaryTrees
open Tree

abbrev Dict (K V : Type*) := Tree (K × V)

def AllKeys (p : K → Prop) : Dict K V → Prop
  | leaf => True
  | node l a r => p a.1 ∧ AllKeys p l ∧ AllKeys p r

theorem AllKeys.mono {p q : K → Prop} {t : Dict K V} (h : AllKeys p t)
    (hp : ∀ k, p k → q k) : AllKeys q t := by
  induction t with
  | leaf => trivial
  | node l a r il ir => exact ⟨hp _ h.1, il h.2.1, ir h.2.2⟩

/-- Graft the right tree at the last leaf on the right spine of the left tree. -/
def join : Dict K V → Dict K V → Dict K V
  | leaf, r => r
  | node l a t, r => node l a (join t r)

theorem all_join {p : K → Prop} {l r : Dict K V} (hl : AllKeys p l)
    (hr : AllKeys p r) : AllKeys p (join l r) := by
  induction l with
  | leaf => exact hr
  | node _ _ _ _ ih => exact ⟨hl.1, hl.2.1, ih hl.2.2⟩

variable [LinearOrder K]

def valid : Dict K V → Prop
  | leaf => True
  | node l a r => valid l ∧ valid r ∧ AllKeys (· < a.1) l ∧ AllKeys (a.1 < ·) r

def lookup : Dict K V → K → Option V
  | leaf, _ => none
  | node l a r, k => if k < a.1 then lookup l k else if a.1 < k then lookup r k else some a.2

def update (k : K) (v : V) : Dict K V → Dict K V
  | leaf => node leaf (k,v) leaf
  | node l a r =>
    if k < a.1 then node (update k v l) a r
    else if a.1 < k then node l a (update k v r)
    else node l (a.1,v) r

def delete (k : K) : Dict K V → Dict K V
  | leaf => leaf
  | node l a r =>
    if k < a.1 then node (delete k l) a r
    else if a.1 < k then node l a (delete k r)
    else join l r

theorem valid_join (k : K) {l r : Dict K V} (vl : valid l) (vr : valid r)
    (hl : AllKeys (· < k) l) (hr : AllKeys (k < ·) r) : valid (join l r) := by
  induction l with
  | leaf => exact vr
  | node s a t _ ih =>
    exact ⟨vl.1, ih vl.2.1 hl.2.2, vl.2.2.1,
      all_join vl.2.2.2 (hr.mono fun _ hy => lt_trans hl.1 hy)⟩

theorem all_update {p : K → Prop} (k : K) (v : V) (t : Dict K V)
    (hk : p k) (ht : AllKeys p t) : AllKeys p (update k v t) := by
  induction t with
  | leaf => exact ⟨hk, trivial, trivial⟩
  | node l a r il ir =>
    rw [update]
    split
    · exact ⟨ht.1, il ht.2.1, ht.2.2⟩
    · split
      · exact ⟨ht.1, ht.2.1, ir ht.2.2⟩
      · exact ht

theorem all_delete {p : K → Prop} (k : K) (t : Dict K V) (ht : AllKeys p t) :
    AllKeys p (delete k t) := by
  induction t with
  | leaf => trivial
  | node l a r il ir =>
    rw [delete]
    split
    · exact ⟨ht.1, il ht.2.1, ht.2.2⟩
    · split
      · exact ⟨ht.1, ht.2.1, ir ht.2.2⟩
      · exact all_join ht.2.1 ht.2.2

theorem valid_update (k : K) (v : V) (t : Dict K V) (h : valid t) :
    valid (update k v t) := by
  induction t with
  | leaf => exact ⟨trivial,trivial,trivial,trivial⟩
  | node l a r il ir =>
    rw [update]
    split
    · next hk => exact ⟨il h.1,h.2.1,all_update k v l hk h.2.2.1,h.2.2.2⟩
    · split
      · next hk => exact ⟨h.1,ir h.2.1,h.2.2.1,all_update k v r hk h.2.2.2⟩
      · exact h

theorem valid_delete (k : K) (t : Dict K V) (h : valid t) : valid (delete k t) := by
  induction t with
  | leaf => trivial
  | node l a r il ir =>
    rw [delete]
    split
    · exact ⟨il h.1,h.2.1,all_delete k l h.2.2.1,h.2.2.2⟩
    · split
      · exact ⟨h.1,ir h.2.1,h.2.2.1,all_delete k r h.2.2.2⟩
      · exact valid_join a.1 h.1 h.2.1 h.2.2.1 h.2.2.2

theorem lookup_absent {p : K → Prop} (q : K) (t : Dict K V)
    (h : AllKeys p t) (hn : ¬ p q) : lookup t q = none := by
  induction t with
  | leaf => rfl
  | node l a r il ir =>
    rw [lookup]
    split
    · exact il h.2.1
    · split
      · exact ir h.2.2
      · next h₁ h₂ =>
          have he : a.1 = q := le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂)
          exact (hn (he ▸ h.1)).elim

theorem lookup_join (k q : K) (l r : Dict K V)
    (hl : AllKeys (· < k) l) (hr : AllKeys (k < ·) r) :
    lookup (join l r) q = if q < k then lookup l q else lookup r q := by
  induction l with
  | leaf =>
    rw [join, lookup]
    split
    · next h => exact lookup_absent q r hr (not_lt_of_ge h.le)
    · rfl
  | node s a t _ ih =>
    have ha : a.1 < k := hl.1
    rw [join, lookup, lookup, ih hl.2.2]
    split_ifs <;> first | rfl | order

theorem lookup_update (k : K) (v : V) (t : Dict K V) :
    lookup (update k v t) = Function.update (lookup t) k (some v) := by
  funext q
  induction t with
  | leaf =>
    simp only [update, lookup, Function.update_apply]
    split_ifs <;> first | rfl | order
  | node l a r il ir =>
    rw [update]
    split
    · simp only [lookup, il, Function.update_apply]
      split_ifs <;> first | rfl | order
    · split
      · simp only [lookup, ir, Function.update_apply]
        split_ifs <;> first | rfl | order
      · simp only [lookup, Function.update_apply]
        split_ifs <;> first | rfl | order

theorem lookup_delete (k : K) (t : Dict K V) (ht : valid t) :
    lookup (delete k t) = Function.update (lookup t) k none := by
  funext q
  induction t with
  | leaf => simp [delete, lookup, Function.update_apply]
  | node l a r il ir =>
    rw [delete]
    split
    · simp only [lookup, il ht.1, Function.update_apply]
      split_ifs <;> first | rfl | order
    · split
      · simp only [lookup, ir ht.2.1, Function.update_apply]
        split_ifs <;> first | rfl | order
      · next h₁ h₂ =>
        have he : k = a.1 := le_antisymm (le_of_not_gt h₂) (le_of_not_gt h₁)
        subst k
        rw [lookup_join a.1 q l r ht.2.2.1 ht.2.2.2, Function.update_apply, lookup]
        by_cases h : q = a.1
        · subst q
          simpa using lookup_absent a.1 r ht.2.2.2 (lt_irrefl _)
        · split_ifs <;> first | rfl | order

def ops : MapOps K V (Dict K V) := ⟨leaf, update, delete, lookup⟩

/-- Every law of Figure 6.2 follows directly from tree invariants. -/
theorem implements_map : MapSpec (ops (K := K) (V := V)) valid where
  empty_inv := trivial
  empty := rfl
  update_inv := valid_update
  update k v t _ := lookup_update k v t
  delete_inv := valid_delete
  delete := lookup_delete

end TreeMap
end FunctionalAlgorithms.AbstractDataTypes
