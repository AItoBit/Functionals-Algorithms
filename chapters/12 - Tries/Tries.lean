import Mathlib.Data.Set.Insert
import Mathlib.Data.List.Basic

/-!
# Chapter 12. Tries

*Functional Algorithms, Verified!* (April 4, 2021, pp. 143–150).
Keys are finite lists. The Boolean at a node records acceptance of the
empty suffix. Compressed paths are verified by refinement to binary tries.
-/

namespace FunctionalAlgorithms.Tries
variable {α : Type*}

namespace Abstract

inductive Trie (α : Type*) where
  | nd (accept : Bool) (edges : α → Option (Trie α))

open Trie

def empty : Trie α := nd false (fun _ => none)

def isin : Trie α → List α → Bool
  | nd b _, [] => b
  | nd _ f, k :: ks => match f k with
    | none => false
    | some t => isin t ks
termination_by _ ks => ks

def keys (t : Trie α) : Set (List α) := {ks | isin t ks = true}

theorem mem_keys (t : Trie α) (ks : List α) : ks ∈ keys t ↔ isin t ks = true := Iff.rfl

theorem isin_empty (ks : List α) : isin empty ks = false := by cases ks <;> simp [empty, isin]

theorem keys_empty : keys (empty : Trie α) = ∅ := by
  ext ks
  simp [mem_keys, isin_empty]

variable [DecidableEq α]

def insert : List α → Trie α → Trie α
  | [], nd _ f => nd true f
  | k :: ks, nd b f =>
    nd b (fun a => if a = k then some (insert ks ((f k).getD empty)) else f a)

def delete : List α → Trie α → Trie α
  | [], nd _ f => nd false f
  | k :: ks, nd b f =>
    nd b (fun a => if a = k then (f k).map (delete ks) else f a)

theorem isin_insert (ks ys : List α) (t : Trie α) :
    isin (insert ks t) ys = true ↔ ys = ks ∨ isin t ys = true := by
  induction ks generalizing ys t with
  | nil => cases t; cases ys <;> simp [insert, isin]
  | cons k ks ih =>
    cases t with
    | nd b f =>
      cases ys with
      | nil => simp [insert, isin]
      | cons a ys =>
        by_cases h : a = k
        · subst a
          cases he : f k <;> simp [insert, isin, he, ih, isin_empty]
        · simp [insert, isin, h]

theorem isin_delete (ks ys : List α) (t : Trie α) :
    isin (delete ks t) ys = true ↔ ys ≠ ks ∧ isin t ys = true := by
  induction ks generalizing ys t with
  | nil => cases t; cases ys <;> simp [delete, isin]
  | cons k ks ih =>
    cases t with
    | nd b f =>
      cases ys with
      | nil => simp [delete, isin]
      | cons a ys =>
        by_cases h : a = k
        · subst a
          cases he : f k <;> simp [delete, isin, he, ih]
        · simp [delete, isin, h]

theorem keys_insert (ks : List α) (t : Trie α) :
    keys (insert ks t) = keys t ∪ {ks} := by
  ext ys; simp only [mem_keys, isin_insert, Set.mem_union, Set.mem_singleton_iff, or_comm]

theorem keys_delete (ks : List α) (t : Trie α) :
    keys (delete ks t) = keys t \ {ks} := by
  ext ys; simp only [mem_keys, isin_delete, Set.mem_diff, Set.mem_singleton_iff, and_comm]

theorem unshrunk (a : α) : delete [a] (insert [a] empty) ≠ empty := by
  intro h
  have he := congrArg (fun t : Trie α => match t with | nd _ f => f a) h
  simp [delete, insert, empty] at he

end Abstract

abbrev Bits := List Bool

def sel2 (k : Bool) (p : α × α) := if k then p.2 else p.1

def mod2 (f : α → α) (k : Bool) (p : α × α) :=
  if k then (p.1, f p.2) else (f p.1, p.2)

namespace Binary
inductive Trie where
  | lf
  | nd (accept : Bool) (left right : Trie)
  deriving DecidableEq, Repr

open Trie
def empty : Trie := lf

def isin : Trie → Bits → Bool
  | lf, _ => false
  | nd b _ _, [] => b
  | nd _ l r, k :: ks => isin (sel2 k (l,r)) ks
termination_by _ ks => ks

def node : Bool → Trie → Trie → Trie
  | false, lf, lf => lf
  | b, l, r => nd b l r

def insert : Bits → Trie → Trie
  | [], lf => nd true lf lf
  | [], nd _ l r => nd true l r
  | false :: ks, lf => nd false (insert ks lf) lf
  | true :: ks, lf => nd false lf (insert ks lf)
  | false :: ks, nd b l r => nd b (insert ks l) r
  | true :: ks, nd b l r => nd b l (insert ks r)

def delete : Bits → Trie → Trie
  | _, lf => lf
  | [], nd _ l r => node false l r
  | false :: ks, nd b l r => node b (delete ks l) r
  | true :: ks, nd b l r => node b l (delete ks r)

def keys (t : Trie) : Set Bits := {ks | isin t ks = true}

theorem mem_keys (t : Trie) (ks : Bits) : ks ∈ keys t ↔ isin t ks = true := Iff.rfl

theorem keys_empty : keys empty = ∅ := by ext ys; simp [mem_keys, empty, isin]

theorem isin_node (b : Bool) (l r : Trie) (ys : Bits) :
    isin (node b l r) ys = isin (nd b l r) ys := by
  cases b <;> cases l <;> cases r <;> try rfl
  cases ys with
  | nil => simp [node, isin]
  | cons a ys => cases a <;> simp [node, isin, sel2]

theorem isin_insert (ks ys : Bits) (t : Trie) :
    isin (insert ks t) ys = true ↔ ys = ks ∨ isin t ys = true := by
  induction ks generalizing ys t with
  | nil =>
    cases t <;> cases ys with
    | nil => simp [insert, isin]
    | cons a ys => cases a <;> simp [insert, isin, sel2]
  | cons k ks ih =>
    cases t <;> cases k <;> cases ys with
    | nil => simp [insert, isin]
    | cons a ys => cases a <;> simp [insert, isin, sel2, ih]

theorem isin_delete (ks ys : Bits) (t : Trie) :
    isin (delete ks t) ys = true ↔ ys ≠ ks ∧ isin t ys = true := by
  induction ks generalizing ys t with
  | nil => cases t <;> cases ys <;> simp [delete, isin_node, isin]
  | cons k ks ih =>
    cases t <;> cases k <;> cases ys with
    | nil => simp [delete, isin_node, isin]
    | cons a ys => cases a <;> simp [delete, isin_node, isin, sel2, ih]

/-- (12.1) -/
theorem keys_insert (ks : Bits) (t : Trie) : keys (insert ks t) = keys t ∪ {ks} := by
  ext ys; simp only [mem_keys, isin_insert, Set.mem_union, Set.mem_singleton_iff, or_comm]

/-- (12.2) -/
theorem keys_delete (ks : Bits) (t : Trie) : keys (delete ks t) = keys t \ {ks} := by
  ext ys; simp only [mem_keys, isin_delete, Set.mem_diff, Set.mem_singleton_iff, and_comm]

/-! ## Exercise 12.2. No non-accepting node has two empty children. -/

def invar : Trie → Prop
  | lf => True
  | nd b l r => (b = true ∨ l ≠ lf ∨ r ≠ lf) ∧ invar l ∧ invar r

theorem invar_node {l r : Trie} (b : Bool) (hl : invar l) (hr : invar r) :
    invar (node b l r) := by
  cases b <;> cases l <;> cases r <;> simp_all [node, invar]

theorem insert_nonempty (ks : Bits) (t : Trie) : insert ks t ≠ lf := by
  intro he
  have h := (isin_insert ks ks t).mpr (.inl rfl)
  rw [he, isin] at h
  contradiction

theorem invar_insert (ks : Bits) {t : Trie} (h : invar t) : invar (insert ks t) := by
  induction ks generalizing t with
  | nil =>
    cases t with
    | lf => exact ⟨.inl rfl, trivial, trivial⟩
    | nd b l r => exact ⟨.inl rfl, h.2⟩
  | cons k ks ih =>
    cases t with
    | lf =>
      have hi := ih (t := lf) trivial
      cases k <;> simp [insert, invar, hi, insert_nonempty]
    | nd b l r =>
      cases k
      · exact ⟨.inr (.inl (insert_nonempty _ _)), ih h.2.1, h.2.2⟩
      · exact ⟨.inr (.inr (insert_nonempty _ _)), h.2.1, ih h.2.2⟩

theorem invar_delete (ks : Bits) {t : Trie} (h : invar t) : invar (delete ks t) := by
  induction ks generalizing t with
  | nil =>
    cases t with
    | lf => trivial
    | nd b l r => exact invar_node _ h.2.1 h.2.2
  | cons k ks ih =>
    cases t with
    | lf => simp [delete, invar]
    | nd b l r =>
      cases k
      · exact invar_node b (ih h.2.1) h.2.2
      · exact invar_node b h.2.1 (ih h.2.2)

theorem nonempty_of_invar {t : Trie} (h : invar t) (hn : t ≠ lf) : (keys t).Nonempty := by
  induction t with
  | lf => contradiction
  | nd b l r il ir =>
    rcases h with ⟨hb | hl | hr, h₁, h₂⟩
    · exact ⟨[], by simp [mem_keys, isin, hb]⟩
    · obtain ⟨xs, hx⟩ := il h₁ hl
      exact ⟨false :: xs, by simpa [mem_keys, isin, sel2] using hx⟩
    · obtain ⟨xs, hx⟩ := ir h₂ hr
      exact ⟨true :: xs, by simpa [mem_keys, isin, sel2] using hx⟩

end Binary

/-! ## 12.3 Binary Patricia tries -/
namespace Patricia
open Binary Binary.Trie

inductive TrieP where
  | lfP
  | ndP (path : Bits) (accept : Bool) (left right : TrieP)
  deriving DecidableEq, Repr

open TrieP

def emptyP := lfP

def nodeP : Bits → Bool → TrieP → TrieP → TrieP
  | _, false, lfP, lfP => lfP
  | ps, b, l, r => ndP ps b l r

def prefix_trie : Bits → Trie → Trie
  | [], t => t
  | false :: ps, t => nd false (prefix_trie ps t) lf
  | true :: ps, t => nd false lf (prefix_trie ps t)

def abs_trieP : TrieP → Trie
  | lfP => lf
  | ndP ps b l r => prefix_trie ps (nd b (abs_trieP l) (abs_trieP r))

def keysP (t : TrieP) := keys (abs_trieP t)

def isinP : TrieP → Bits → Bool
  | lfP, _ => false
  | ndP ps b l r, ks =>
    if ps = ks.take ps.length then
      match ks.drop ps.length with
      | [] => b
      | false :: ys => isinP l ys
      | true :: ys => isinP r ys
    else false

/-- Longest common prefix, with both unmatched suffixes. -/
def split : Bits → Bits → Bits × Bits × Bits
  | [], ps => ([], [], ps)
  | k :: ks, [] => ([], k :: ks, [])
  | k :: ks, p :: ps =>
    if k = p then
      let q := split ks ps
      (k :: q.1, q.2)
    else ([], k :: ks, p :: ps)

def Diverge : Bits → Bits → Prop
  | k :: _, p :: _ => k ≠ p
  | _, _ => True

theorem split_spec (ks ps : Bits) :
    let q := split ks ps
    ks = q.1 ++ q.2.1 ∧ ps = q.1 ++ q.2.2 ∧ Diverge q.2.1 q.2.2 := by
  induction ks generalizing ps with
  | nil => simp [split, Diverge]
  | cons k ks ih =>
    cases ps with
    | nil => simp [split, Diverge]
    | cons p ps =>
      by_cases h : k = p
      · subst p
        simpa [split] using ih ps
      · simp [split, h, Diverge]

def insertP (ks : Bits) : TrieP → TrieP
  | lfP => ndP ks true lfP lfP
  | ndP ps b l r =>
    match split ks ps with
    | (_, [], []) => ndP ps true l r
    | (qs, [], false :: ps') => ndP qs true (ndP ps' b l r) lfP
    | (qs, [], true :: ps') => ndP qs true lfP (ndP ps' b l r)
    | (_, false :: ks', []) => ndP ps b (insertP ks' l) r
    | (_, true :: ks', []) => ndP ps b l (insertP ks' r)
    | (qs, false :: ks', _ :: ps') => ndP qs false (ndP ks' true lfP lfP) (ndP ps' b l r)
    | (qs, true :: ks', _ :: ps') => ndP qs false (ndP ps' b l r) (ndP ks' true lfP lfP)

def deleteP (ks : Bits) : TrieP → TrieP
  | lfP => lfP
  | ndP ps b l r =>
    match split ks ps with
    | (_, _, _ :: _) => ndP ps b l r
    | (_, false :: ks', []) => nodeP ps b (deleteP ks' l) r
    | (_, true :: ks', []) => nodeP ps b l (deleteP ks' r)
    | (_, [], []) => nodeP ps false l r

theorem isin_prefix (ps : Bits) (t : Trie) (ks : Bits) :
    isin (prefix_trie ps t) ks = true ↔
      ps = ks.take ps.length ∧ isin t (ks.drop ps.length) = true := by
  induction ps generalizing ks with
  | nil => simp [prefix_trie]
  | cons p ps ih =>
    cases ks with
    | nil => cases p <;> simp [prefix_trie, isin]
    | cons k ks => cases p <;> cases k <;> simp [prefix_trie, isin, sel2, ih]

/-- Equation (12.3). -/
theorem isinP_eq (t : TrieP) (ks : Bits) : isinP t ks = isin (abs_trieP t) ks := by
  induction t generalizing ks with
  | lfP => simp [isinP, abs_trieP, isin]
  | ndP ps b l r il ir =>
    apply Bool.eq_iff_iff.mpr
    rw [abs_trieP, isin_prefix, isinP]
    split
    · rename_i h
      rw [and_iff_right h]
      cases ks.drop ps.length with
      | nil => simp [isin]
      | cons k ys => cases k <;> simp [isin, sel2, il, ir]
    · rename_i h
      simp [h]

theorem prefix_append (ps qs : Bits) (t : Trie) :
    prefix_trie (ps ++ qs) t = prefix_trie ps (prefix_trie qs t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [prefix_trie, ih]

theorem prefix_insert_empty (ks : Bits) :
    prefix_trie ks (nd true lf lf) = Binary.insert ks lf := by
  induction ks with
  | nil => rfl
  | cons k ks ih => cases k <;> simp [prefix_trie, Binary.insert, ih]

theorem insert_prefix (ps ks : Bits) (t : Trie) :
    Binary.insert (ps ++ ks) (prefix_trie ps t) = prefix_trie ps (Binary.insert ks t) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [prefix_trie, Binary.insert, ih]

theorem insert_exact (ps : Bits) (b : Bool) (l r : Trie) :
    Binary.insert ps (prefix_trie ps (nd b l r)) = prefix_trie ps (nd true l r) := by
  simpa [Binary.insert] using insert_prefix ps [] (nd b l r)

/-- Equation (12.4). -/
theorem abs_insertP (t : TrieP) (ks : Bits) :
    abs_trieP (insertP ks t) = Binary.insert ks (abs_trieP t) := by
  induction t generalizing ks with
  | lfP => exact prefix_insert_empty ks
  | ndP ps b l r il ir =>
    have h := split_spec ks ps
    rw [insertP]
    obtain ⟨qs, us, vs, he⟩ : ∃ qs us vs, split ks ps = (qs, us, vs) :=
      ⟨_, _, _, rfl⟩
    rw [he] at h ⊢
    obtain ⟨hk, hp, hd⟩ := h
    dsimp only at hk hp hd
    subst ks ps
    conv_rhs => rw [abs_trieP, prefix_append, insert_prefix]
    cases us with
    | nil => cases vs with
      | nil => simp [abs_trieP, prefix_trie, Binary.insert]
      | cons p vs => cases p <;> simp [abs_trieP, prefix_trie, Binary.insert]
    | cons k us => cases vs with
      | nil => cases k <;> simp [abs_trieP, prefix_trie, Binary.insert, il, ir]
      | cons p vs =>
        cases k <;> cases p <;>
          simp [Diverge, abs_trieP, prefix_trie, Binary.insert, prefix_insert_empty] at hd ⊢

theorem prefix_not_leaf (ps : Bits) (b : Bool) (l r : Trie) :
    prefix_trie ps (nd b l r) ≠ lf := by
  cases ps with
  | nil => simp [prefix_trie]
  | cons p ps => cases p <;> simp [prefix_trie]

theorem abs_eq_lf (t : TrieP) : abs_trieP t = lf ↔ t = lfP := by
  cases t with
  | lfP => simp [abs_trieP]
  | ndP ps b l r => simp [abs_trieP, prefix_not_leaf]

theorem delete_prefix (ps ks : Bits) (t : Trie) :
    delete (ps ++ ks) (prefix_trie ps t) =
      if delete ks t = lf then lf else prefix_trie ps (delete ks t) := by
  induction ps with
  | nil => simp [prefix_trie]
  | cons p ps ih =>
    cases he : delete ks t with
    | lf => cases p <;> simp [prefix_trie, delete, ih, he, node]
    | nd b l r =>
      have hn := prefix_not_leaf ps b l r
      cases p <;> simp [prefix_trie, delete, ih, he, node] <;> split <;> grind

theorem delete_exact (ps : Bits) (b : Bool) (l r : Trie) :
    delete ps (prefix_trie ps (nd b l r)) =
      if l = lf ∧ r = lf then lf else prefix_trie ps (nd false l r) := by
  have h := delete_prefix ps [] (nd b l r)
  cases l <;> cases r <;> simpa [delete, node] using h

theorem abs_nodeP (ps : Bits) (b : Bool) (l r : TrieP) :
    abs_trieP (nodeP ps b l r) =
      let t := node b (abs_trieP l) (abs_trieP r)
      if t = lf then lf else prefix_trie ps t := by
  have hnode : ∀ b l r, node b l r =
      if b = false ∧ l = lf ∧ r = lf then lf else nd b l r := by
    intro b l r; cases b <;> cases l <;> cases r <;> rfl
  have hnodeP : ∀ b l r, nodeP ps b l r =
      if b = false ∧ l = lfP ∧ r = lfP then lfP else ndP ps b l r := by
    intro b l r; cases b <;> cases l <;> cases r <;> rfl
  rw [hnodeP, hnode]
  simp only [abs_eq_lf]
  split <;> simp [abs_trieP]

theorem delete_diverge (ks : Bits) (p : Bool) (ps : Bits) (b : Bool) (l r : Trie)
    (hd : Diverge ks (p :: ps)) :
    delete ks (prefix_trie (p :: ps) (nd b l r)) = prefix_trie (p :: ps) (nd b l r) := by
  cases he : prefix_trie ps (nd b l r) with
  | lf => exact (prefix_not_leaf ps b l r he).elim
  | nd c u v =>
    cases ks with
    | nil => cases p <;> simp [prefix_trie, he, delete, node]
    | cons k ks =>
      cases k <;> cases p <;> simp [Diverge, prefix_trie, he, delete, node] at hd ⊢

/-- Equation (12.5). A mismatch in a compressed path leaves the node intact. -/
theorem abs_deleteP (t : TrieP) (ks : Bits) :
    abs_trieP (deleteP ks t) = delete ks (abs_trieP t) := by
  induction t generalizing ks with
  | lfP => simp [deleteP, abs_trieP, delete]
  | ndP ps b l r il ir =>
    have h := split_spec ks ps
    rw [deleteP]
    obtain ⟨qs, us, vs, he⟩ : ∃ qs us vs, split ks ps = (qs, us, vs) :=
      ⟨_, _, _, rfl⟩
    rw [he] at h ⊢
    obtain ⟨hk, hp, hd⟩ := h
    dsimp only at hk hp hd
    subst ks ps
    conv_rhs => rw [abs_trieP, prefix_append, delete_prefix]
    cases vs with
    | nil =>
      cases us with
      | nil => simp [abs_nodeP, prefix_trie, delete]
      | cons k us => cases k <;> simp [abs_nodeP, prefix_trie, delete, il, ir]
    | cons p vs =>
      rw [delete_diverge _ _ _ _ _ _ hd, if_neg (prefix_not_leaf _ _ _ _)]
      simp only [abs_trieP, prefix_append]

theorem keysP_empty : keysP emptyP = ∅ := keys_empty

theorem keysP_insert (ks : Bits) (t : TrieP) :
    keysP (insertP ks t) = keysP t ∪ {ks} := by
  rw [keysP, abs_insertP, keys_insert]; rfl

theorem keysP_delete (ks : Bits) (t : TrieP) :
    keysP (deleteP ks t) = keysP t \ {ks} := by
  rw [keysP, abs_deleteP, keys_delete]; rfl

end Patricia

/-! ## Exercise 12.1. Separate accepting and non-accepting constructors -/
namespace Tagged

inductive Trie where
  | lf
  | accept (left right : Trie)
  | reject (left right : Trie)
  deriving DecidableEq, Repr

open Trie

def shrink : Trie → Trie → Trie
  | lf, lf => lf
  | l, r => reject l r

def isin : Trie → Bits → Bool
  | lf, _ => false
  | accept _ _, [] => true
  | reject _ _, [] => false
  | accept l r, k :: ks | reject l r, k :: ks => isin (sel2 k (l, r)) ks
termination_by _ ks => ks

def insert : Bits → Trie → Trie
  | [], lf => accept lf lf
  | [], accept l r | [], reject l r => accept l r
  | false :: ks, lf => reject (insert ks lf) lf
  | true :: ks, lf => reject lf (insert ks lf)
  | false :: ks, reject l r => reject (insert ks l) r
  | true :: ks, reject l r => reject l (insert ks r)
  | false :: ks, accept l r => accept (insert ks l) r
  | true :: ks, accept l r => accept l (insert ks r)

def delete : Bits → Trie → Trie
  | _, lf => lf
  | [], accept l r | [], reject l r => shrink l r
  | false :: ks, reject l r => shrink (delete ks l) r
  | true :: ks, reject l r => shrink l (delete ks r)
  | false :: ks, accept l r => accept (delete ks l) r
  | true :: ks, accept l r => accept l (delete ks r)

def toBinary : Trie → Binary.Trie
  | lf => .lf
  | accept l r => .nd true (toBinary l) (toBinary r)
  | reject l r => .nd false (toBinary l) (toBinary r)

theorem shrink_eq (l r : Trie) :
    toBinary (shrink l r) = Binary.node false (toBinary l) (toBinary r) := by
  cases l <;> cases r <;> rfl

theorem isin_eq (t : Trie) (ks : Bits) : isin t ks = Binary.isin (toBinary t) ks := by
  induction ks generalizing t with
  | nil => cases t <;> simp [isin, toBinary, Binary.isin]
  | cons k ks ih => cases t <;> cases k <;> simp [isin, toBinary, Binary.isin, sel2, ih]

theorem insert_eq (ks : Bits) (t : Trie) :
    toBinary (insert ks t) = Binary.insert ks (toBinary t) := by
  induction ks generalizing t with
  | nil => cases t <;> rfl
  | cons k ks ih => cases t <;> cases k <;> simp [insert, toBinary, Binary.insert, ih]

theorem delete_eq (ks : Bits) (t : Trie) :
    toBinary (delete ks t) = Binary.delete ks (toBinary t) := by
  induction ks generalizing t with
  | nil => cases t <;> simp [delete, shrink_eq, toBinary, Binary.delete]
  | cons k ks ih => cases t <;> cases k <;>
      simp [delete, shrink_eq, toBinary, Binary.delete, ih, Binary.node]

def keys (t : Trie) := Binary.keys (toBinary t)

theorem mem_keys (t : Trie) (ks : Bits) : ks ∈ keys t ↔ isin t ks = true := by
  rw [isin_eq]; rfl

theorem keys_empty : keys lf = ∅ := Binary.keys_empty

theorem keys_insert (ks : Bits) (t : Trie) : keys (insert ks t) = keys t ∪ {ks} := by
  rw [keys, insert_eq, Binary.keys_insert]; rfl

theorem keys_delete (ks : Bits) (t : Trie) : keys (delete ks t) = keys t \ {ks} := by
  rw [keys, delete_eq, Binary.keys_delete]; rfl

end Tagged
end FunctionalAlgorithms.Tries
