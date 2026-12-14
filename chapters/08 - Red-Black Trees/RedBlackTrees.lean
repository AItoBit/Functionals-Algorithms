import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Image

/-!
# Chapter 8. Red-black trees

Based on *Functional Algorithms, Verified!* (April 4, 2021), pp. 91–99.
Separate constructors encode red and black internal nodes. The structural
invariants are independent of any order or distinctness condition on keys.
-/

namespace FunctionalAlgorithms.RedBlackTrees

inductive Color where
  | Red | Black
  deriving DecidableEq, Repr

inductive Tree (α : Type*) where
  | E
  | R (l : Tree α) (a : α) (r : Tree α)
  | B (l : Tree α) (a : α) (r : Tree α)
  deriving Repr

open Tree Color
variable {α : Type*}

@[simp] def color : Tree α → Color
  | E | B .. => Black
  | R .. => Red

@[simp] def paint (c : Color) : Tree α → Tree α
  | E => E
  | R l a r | B l a r => if c = Black then B l a r else R l a r

@[simp] def inorder : Tree α → List α
  | E => []
  | R l a r | B l a r => inorder l ++ a :: inorder r

@[simp] def height : Tree α → ℕ
  | E => 0
  | R l _ r | B l _ r => max (height l) (height r) + 1

@[simp] def leaves : Tree α → ℕ
  | E => 1
  | R l _ r | B l _ r => leaves l + leaves r

/-! ## 8.1. Invariants -/

@[simp] def invc : Tree α → Prop
  | E => True
  | R l _ r => color l = Black ∧ color r = Black ∧ invc l ∧ invc r
  | B l _ r => invc l ∧ invc r

@[simp] def bh : Tree α → ℕ
  | E => 0
  | R l _ _ => bh l
  | B l _ _ => bh l + 1

@[simp] def invh : Tree α → Prop
  | E => True
  | R l _ r | B l _ r => bh l = bh r ∧ invh l ∧ invh r

def rbt (t : Tree α) := invc t ∧ invh t ∧ color t = Black

def invc2 (t : Tree α) := invc (paint Black t)

theorem invc_weak {t : Tree α} (hc : invc t) : invc2 t := by
  cases t <;> simp_all [invc2]

theorem invc_of_black {t : Tree α} (hc : invc2 t) (hk : color t = Black) : invc t := by
  cases t <;> simp_all [invc2]

theorem blacken {t : Tree α} (hc : invc2 t) (hh : invh t) : rbt (paint Black t) := by
  cases t <;> simp_all [invc2, rbt]

theorem inorder_paint (c : Color) (t : Tree α) : inorder (paint c t) = inorder t := by
  cases t <;> cases c <;> simp

/-- §8.1.1. A red root can add at most one extra level. -/
theorem height_bh (t : Tree α) (hc : invc t) (hh : invh t) :
    height t ≤ 2 * bh t + if color t = Black then 0 else 1 := by
  induction t with
  | E => simp
  | R l a r il ir =>
    obtain ⟨hl, hr, cl, cr⟩ := hc
    obtain ⟨eq, ll, rr⟩ := hh
    specialize il cl ll
    specialize ir cr rr
    rw [if_pos hl] at il
    rw [if_pos hr] at ir
    simp
    omega
  | B l a r il ir =>
    obtain ⟨cl, cr⟩ := hc
    obtain ⟨eq, ll, rr⟩ := hh
    specialize il cl ll
    specialize ir cr rr
    simp only [height, bh, color]
    split_ifs at * <;> omega

theorem pow_bh_le_leaves (t : Tree α) (hh : invh t) : 2 ^ bh t ≤ leaves t := by
  induction t with
  | E => exact le_rfl
  | R l a r il ir => exact Nat.le_add_right_of_le (il hh.2.1)
  | B l a r il ir =>
    obtain ⟨eq, ll, rr⟩ := hh
    specialize il ll
    specialize ir rr
    simp only [bh, leaves, Nat.pow_succ, Nat.mul_two, eq] at il ⊢
    omega

/-- The integer logarithm gives a stronger bound than the real logarithm. -/
theorem height_log (t : Tree α) (h : rbt t) : height t ≤ 2 * Nat.log 2 (leaves t) := by
  obtain ⟨hc, hh, hk⟩ := h
  have hb := height_bh t hc hh
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (pow_bh_le_leaves t hh)
  rw [if_pos hk] at hb
  omega

/-- Exercise 8.1, with +1 in place of +2. -/
theorem height_log_relaxed (t : Tree α) (hc : invc t) (hh : invh t) :
    height t ≤ 2 * Nat.log 2 (leaves t) + 1 := by
  have hb := height_bh t hc hh
  have hlog := Nat.le_log_of_pow_le (by decide : 1 < 2) (pow_bh_le_leaves t hh)
  split at hb <;> omega

/-- Exercise 8.2. Count the black nodes on all paths to leaves. -/
@[simp] def bhs : Tree α → Set ℕ
  | E => {0}
  | R l _ r => bhs l ∪ bhs r
  | B l _ r => Nat.succ '' (bhs l ∪ bhs r)

theorem bh_mem_bhs (t : Tree α) : bh t ∈ bhs t := by
  induction t with
  | E => exact rfl
  | R l a r il ir => exact Or.inl il
  | B l a r il ir => exact ⟨bh l, Or.inl il, rfl⟩

theorem invh_iff_bhs (t : Tree α) : invh t ↔ bhs t = {bh t} := by
  suffices invh t ↔ ∀ m ∈ bhs t, m = bh t by
    rw [Set.eq_singleton_iff_unique_mem, and_iff_right (bh_mem_bhs t)]
    exact this
  induction t with
  | E => simp
  | R l a r il ir | B l a r il ir =>
    simp only [invh, il, ir, bhs, bh, Set.forall_mem_image, Nat.succ.injEq,
      Set.mem_union]
    have hm := bh_mem_bhs r
    constructor
    · rintro ⟨e, hl, hr⟩ m (h | h)
      · exact hl m h
      · exact (hr m h).trans e.symm
    · intro h
      have e := @h _ (Or.inr hm)
      exact ⟨e.symm, fun m hx => @h m (Or.inl hx), fun m hx => (@h m (Or.inr hx)).trans e.symm⟩

/-! ## 8.2.1. Insertion (Fig. 8.1) -/

def baliL : Tree α → α → Tree α → Tree α
  | R (R t₁ a t₂) b t₃, c, t₄ => R (B t₁ a t₂) b (B t₃ c t₄)
  | R t₁ a (R t₂ b t₃), c, t₄ => R (B t₁ a t₂) b (B t₃ c t₄)
  | l, a, r => B l a r

def baliR : Tree α → α → Tree α → Tree α
  | t₁, a, R t₂ b (R t₃ c t₄) => R (B t₁ a t₂) b (B t₃ c t₄)
  | t₁, a, R (R t₂ b t₃) c t₄ => R (B t₁ a t₂) b (B t₃ c t₄)
  | l, a, r => B l a r

theorem baliL_ok (l : Tree α) (a : α) (r : Tree α) (hl : invh l) (hr : invh r)
    (cl : invc2 l) (cr : invc r) (eq : bh l = bh r) :
    invc (baliL l a r) ∧ invh (baliL l a r) ∧ bh (baliL l a r) = bh l + 1 := by
  cases l with
  | R u b v => cases u <;> cases v <;> simp [baliL, invc2] at * <;> grind
  | _ => simp_all [baliL, invc2]

theorem baliR_ok (l : Tree α) (a : α) (r : Tree α) (hl : invh l) (hr : invh r)
    (cl : invc l) (cr : invc2 r) (eq : bh l = bh r) :
    invc (baliR l a r) ∧ invh (baliR l a r) ∧ bh (baliR l a r) = bh l + 1 := by
  cases r with
  | R u b v => cases u <;> cases v <;> simp [baliR, invc2] at * <;> grind
  | _ => simp_all [baliR, invc2]

section Ordered
variable [LinearOrder α]

def isin (x : α) : Tree α → Bool
  | E => false
  | R l a r | B l a r =>
    if x < a then isin x l else if a < x then isin x r else true

def ins (x : α) : Tree α → Tree α
  | E => R E x E
  | R l a r =>
    if x < a then R (ins x l) a r else if a < x then R l a (ins x r) else R l a r
  | B l a r =>
    if x < a then baliL (ins x l) a r else if a < x then baliR l a (ins x r) else B l a r

def insert (x : α) (t : Tree α) := paint Black (ins x t)

theorem ins_ok (x : α) (t : Tree α) (hc : invc t) (hh : invh t) :
    invc2 (ins x t) ∧ (color t = Black → invc (ins x t)) ∧
      invh (ins x t) ∧ bh (ins x t) = bh t := by
  induction t with
  | E => simp [ins, invc2]
  | R l a r il ir =>
    obtain ⟨hl, hr, cl, cr⟩ := hc
    obtain ⟨eq, ll, rr⟩ := hh
    specialize il cl ll
    specialize ir cr rr
    have vl := il.2.1 hl
    have vr := ir.2.1 hr
    rw [ins]
    split_ifs <;> simp [invc2, vl, vr, il.2.2, ir.2.2, eq, cl, cr, ll, rr]
  | B l a r il ir =>
    obtain ⟨cl, cr⟩ := hc
    obtain ⟨eq, ll, rr⟩ := hh
    specialize il cl ll
    specialize ir cr rr
    rw [ins]
    split_ifs
    · obtain ⟨c, h, e⟩ := baliL_ok (ins x l) a r il.2.2.1 rr il.1 cr (il.2.2.2.trans eq)
      exact ⟨invc_weak c, fun _ => c, h, e.trans (congrArg Nat.succ il.2.2.2)⟩
    · obtain ⟨c, h, e⟩ := baliR_ok l a (ins x r) ll ir.2.2.1 cl ir.1 (eq.trans ir.2.2.2.symm)
      exact ⟨invc_weak c, fun _ => c, h, e⟩
    · simp [invc2, cl, cr, eq, ll, rr]

theorem rbt_insert (x : α) (t : Tree α) (ht : rbt t) : rbt (insert x t) := by
  have h := ins_ok x t ht.1 ht.2.1
  exact blacken h.1 h.2.2.1

theorem ins_example : ins 1 (B (R E 0 E) 2 (R E 3 E)) = R (B E 0 E) 1 (B E 2 (R E 3 E)) :=
  rfl

end Ordered

/-! ## 8.2.2. Deletion by replacement (Fig. 8.2) -/

def baldL : Tree α → α → Tree α → Tree α
  | R u a v, b, w => R (B u a v) b w
  | u, a, B v b w => baliR u a (R v b w)
  | u, a, R (B v b w) c z => R (B u a v) b (baliR w c (paint Red z))
  | l, a, r => R l a r

def baldR : Tree α → α → Tree α → Tree α
  | u, a, R v b w => R u a (B v b w)
  | B u a v, b, w => baliL (R u a v) b w
  | R u a (B v b w), c, z => R (baliL (paint Red u) a v) b (B w c z)
  | l, a, r => R l a r

theorem paint_red_ok (t : Tree α) (h : invh t) (c : invc t) (b : color t = Black)
    (p : 0 < bh t) : invh (paint Red t) ∧ invc2 (paint Red t) ∧
      bh (paint Red t) + 1 = bh t := by
  cases t <;> simp_all [invc2]

theorem nonred {t : Tree α} (h : ∀ l a r, t = R l a r → False) : color t = Black := by
  cases t <;> simp_all

/-- Lemma 8.4. -/
theorem baldL_ok (l : Tree α) (a : α) (r : Tree α) (hl : invh l) (hr : invh r)
    (eq : bh l + 1 = bh r) (cl : invc2 l) (cr : invc r) :
    invh (baldL l a r) ∧ bh (baldL l a r) = bh r ∧ invc2 (baldL l a r) ∧
      (color r = Black → invc (baldL l a r)) := by
  unfold baldL
  split
  · simp [invc2] at *; grind
  · rename_i v b w hn
    obtain ⟨c, h, e⟩ := baliR_ok l a (R v b w) hl hr (invc_of_black cl (nonred hn))
      cr (Nat.succ.inj eq)
    exact ⟨h, e.trans eq, invc_weak c, fun _ => c⟩
  · rename_i v b w c z hn
    have vl := invc_of_black cl (nonred hn)
    simp only [invh, invc, bh, color] at hr cr eq
    obtain ⟨hz, cz, ez⟩ := paint_red_ok z hr.2.2 cr.2.2.2 cr.2.1 (by omega)
    obtain ⟨cb, hb, eb⟩ := baliR_ok w c (paint Red z) hr.2.1.2.2 hz cr.2.2.1.2 cz
      (by omega)
    exact ⟨⟨eq.trans ((congrArg Nat.succ hr.2.1.1).trans eb.symm),
      ⟨Nat.succ.inj eq, hl, hr.2.1.2.1⟩, hb⟩, eq, ⟨⟨vl, cr.2.2.1.1⟩, cb⟩,
      fun h => by simp at h⟩
  · rename_i _ hn hn'
    exfalso
    cases r with
    | E => simp at eq
    | B => exact hn _ _ _ rfl
    | R v c z =>
      cases v with
      | E => simp at eq
      | B => exact hn' _ _ _ _ _ rfl
      | R => simp at cr

/-- Lemma 8.5. -/
theorem baldR_ok (l : Tree α) (a : α) (r : Tree α) (hl : invh l) (hr : invh r)
    (eq : bh l = bh r + 1) (cl : invc l) (cr : invc2 r) :
    invh (baldR l a r) ∧ bh (baldR l a r) = bh l ∧ invc2 (baldR l a r) ∧
      (color l = Black → invc (baldR l a r)) := by
  unfold baldR
  split
  · simp [invc2] at *; grind
  · rename_i u a' v hn
    obtain ⟨c, h, e⟩ := baliL_ok (R u a' v) a r hl hr cl (invc_of_black cr (nonred hn))
      (Nat.succ.inj eq)
    exact ⟨h, e, invc_weak c, fun _ => c⟩
  · rename_i u a' v b w hn
    have vr := invc_of_black cr (nonred hn)
    simp only [invh, invc, bh, color] at hl cl eq
    obtain ⟨hu, cu, eu⟩ := paint_red_ok u hl.2.1 cl.2.2.1 cl.1 (by omega)
    obtain ⟨cb, hb, eb⟩ := baliL_ok (paint Red u) a' v hu hl.2.2.2.1 cu cl.2.2.2.1
      (by omega)
    have e : bh v = bh r := Nat.succ.inj (hl.1.symm.trans eq)
    exact ⟨⟨eb.trans (eu.trans (hl.1.trans (congrArg Nat.succ (hl.2.2.1)))),
      hb, ⟨hl.2.2.1.symm.trans e, hl.2.2.2.2, hr⟩⟩, eb.trans eu,
      ⟨cb, ⟨cl.2.2.2.2, vr⟩⟩, fun h => by simp at h⟩
  · rename_i hn hn' _
    exfalso
    cases l with
    | E => simp at eq
    | B => exact hn _ _ _ rfl
    | R u a' v =>
      cases v with
      | E => simp at hl eq; omega
      | B => exact hn' _ _ _ _ _ rfl
      | R => simp at cl

/-- Shared postcondition for Lemmas 8.1 and 8.2. -/
def DelSpec (t u : Tree α) : Prop :=
  invh u ∧ (color t = Red → bh u = bh t ∧ invc u) ∧
    (color t = Black → bh u = bh t - 1 ∧ invc2 u)

/-- The parent after a recursive deletion, before its original color is considered.
This is also exactly the conclusion of Lemma 8.6. -/
def ParentSpec (l r u : Tree α) : Prop :=
  invh u ∧ bh u = bh l ∧ invc2 u ∧ (color l = Black ∧ color r = Black → invc u)

theorem ParentSpec.red {l r u : Tree α} {a : α} (h : ParentSpec l r u)
    (c : invc (R l a r)) : DelSpec (R l a r) u :=
  ⟨h.1, fun _ => ⟨h.2.1, h.2.2.2 ⟨c.1, c.2.1⟩⟩, fun h => by simp at h⟩

theorem ParentSpec.black {l r u : Tree α} {a : α} (h : ParentSpec l r u) :
    DelSpec (B l a r) u :=
  ⟨h.1, fun h => by simp at h, fun _ => ⟨h.2.1, h.2.2.1⟩⟩

def fixL (old u : Tree α) (a : α) (r : Tree α) : Tree α :=
  match old with
  | B .. => baldL u a r
  | _ => R u a r

def fixR (l : Tree α) (a : α) (old u : Tree α) : Tree α :=
  match old with
  | B .. => baldR l a u
  | _ => R l a u

theorem fixL_ok (l u : Tree α) (a : α) (r : Tree α) (hr : invh r) (cr : invc r)
    (eq : bh l = bh r) (h : DelSpec l u) (he : l = E → u = E) :
    ParentSpec l r (fixL l u a r) := by
  cases l with
  | E =>

    rw [he rfl]
    exact ⟨⟨eq, trivial, hr⟩, rfl, ⟨trivial, cr⟩, fun hh => ⟨rfl, hh.2, trivial, cr⟩⟩
  | R v b w =>
    obtain ⟨e, c⟩ := h.2.1 rfl
    exact ⟨⟨e.trans eq, h.1, hr⟩, e, ⟨c, cr⟩, fun ⟨h, _⟩ => by simp at h⟩
  | B v b w =>
    obtain ⟨e, c⟩ := h.2.2 rfl
    obtain ⟨hv, ev, cv, cv'⟩ := baldL_ok u a r h.1 hr ((congrArg Nat.succ e).trans eq) c cr
    exact ⟨hv, ev.trans eq.symm, cv, fun hh => cv' hh.2⟩

theorem fixR_ok (l : Tree α) (a : α) (r u : Tree α) (hl : invh l) (cl : invc l)
    (eq : bh l = bh r) (h : DelSpec r u) (he : r = E → u = E) :
    ParentSpec l r (fixR l a r u) := by
  cases r with
  | E =>
    rw [he rfl]
    exact ⟨⟨eq, hl, trivial⟩, rfl, ⟨cl, trivial⟩, fun hh => ⟨hh.1, rfl, cl, trivial⟩⟩
  | R v b w =>
    obtain ⟨e, c⟩ := h.2.1 rfl
    exact ⟨⟨eq.trans e.symm, hl, h.1⟩, rfl, ⟨cl, c⟩, fun ⟨_, h⟩ => by simp at h⟩
  | B v b w =>
    obtain ⟨e, c⟩ := h.2.2 rfl
    obtain ⟨hv, ev, cv, cv'⟩ := baldR_ok l a u hl h.1 (eq.trans (congrArg Nat.succ e.symm)) cl c
    exact ⟨hv, ev, cv, fun hh => cv' hh.1⟩

/-- The extra argument totalizes the undefined empty case and is ignored on
nonempty input. At a node it suffices to pass that node's key as fallback. -/
def split_min (d : α) : Tree α → α × Tree α
  | E => (d, E)
  | R l a r | B l a r =>
    match l with
    | E => (a, r)
    | _ => let q := split_min d l; (q.1, fixL l q.2 a r)

private theorem split_step (d a : α) (l r : Tree α) (hh : invh l) (ch : invh r)
    (cc : invc r) (eq : bh l = bh r)
    (ih : invh l → invc l → DelSpec l (split_min d l).2) (cl : invc l) :
    ParentSpec l r (match l with
      | E => r
      | _ => fixL l (split_min d l).2 a r) := by
  cases l with
  | E => exact ⟨ch, eq.symm, invc_weak cc, fun _ => cc⟩
  | _ => exact fixL_ok _ _ _ _ ch cc eq (ih hh cl) (fun h => by contradiction)

/-- Lemma 8.1. The totalization also satisfies the conclusion at the leaf. -/
theorem split_min_ok (d : α) (t : Tree α) (hh : invh t) (hc : invc t) :
    DelSpec t (split_min d t).2 := by
  induction t with
  | E => simp [DelSpec, split_min, invc2]
  | R l a r il ir =>
    have h := split_step d a l r hh.2.1 hh.2.2 hc.2.2.2 hh.1 il hc.2.2.1
    cases l <;> exact h.red hc
  | B l a r il ir =>
    have h := split_step d a l r hh.2.1 hh.2.2 hc.2 hh.1 il hc.1
    cases l <;> exact h.black

def replaceRoot (l : Tree α) (a : α) (r : Tree α) :=
  match r with
  | E => l
  | _ => let q := split_min a r; fixR l q.1 r q.2

theorem replaceRoot_ok (l : Tree α) (a : α) (r : Tree α)
    (hl : invh l) (hr : invh r) (eq : bh l = bh r) (cl : invc l) (cr : invc r) :
    ParentSpec l r (replaceRoot l a r) := by
  cases r with
  | E => exact ⟨hl, rfl, invc_weak cl, fun _ => cl⟩
  | _ => exact fixR_ok _ _ _ _ hl cl eq (split_min_ok a _ hr cr) (fun h => by contradiction)

/-! ## 8.2.3. Deletion by joining (Fig. 8.3)

The April 2021 draft prints a red right child in the fallback of the
black/black case. The switch below isolates the single differing constructor.
The literal version fails Lemma 8.6 even for two black singletons.
-/

def glueRed (u : Tree α) (a : α) (m : Tree α) (c : α) (z : Tree α) :=
  match m with
  | R v b w => R (R u a v) b (R w c z)
  | _ => R u a (R m c z)

def glueBlack (printed : Bool) (u : Tree α) (a : α) (m : Tree α) (c : α) (z : Tree α) :=
  match m with
  | R v b w => R (B u a v) b (B w c z)
  | _ => baldL u a (if printed then R m c z else B m c z)

def joinWith (printed : Bool) : Tree α → Tree α → Tree α
  | E, t => t
  | t, E => t
  | R u a v, R w c z => glueRed u a (joinWith printed v w) c z
  | B u a v, B w c z => glueBlack printed u a (joinWith printed v w) c z
  | B u a v, R w c z => R (joinWith printed (B u a v) w) c z
  | R u a v, B w c z => R u a (joinWith printed v (B w c z))
termination_by l r => height l + height r
decreasing_by all_goals (simp; omega)

abbrev join := @joinWith α false
abbrev joinPrinted := @joinWith α true

theorem printed_join_counterexample :
    let l := B E (0 : ℕ) E
    let r := B E (1 : ℕ) E
    rbt l ∧ rbt r ∧ bh l = bh r ∧ bh (joinPrinted l r) ≠ bh l ∧ ¬invc (joinPrinted l r) := by
  simp [joinPrinted, joinWith, rbt, glueBlack, baldL]

private theorem glueRed_ok (u : Tree α) (a : α) (v w : Tree α) (c : α) (z m : Tree α)
    (hl : invh (R u a v)) (hr : invh (R w c z)) (eq : bh (R u a v) = bh (R w c z))
    (cl : invc (R u a v)) (cr : invc (R w c z)) (ih : ParentSpec v w m) :
    ParentSpec (R u a v) (R w c z) (glueRed u a m c z) := by
  have cm := ih.2.2.2 ⟨cl.2.1, cr.1⟩
  cases m <;> simp [ParentSpec, glueRed, invc2] at * <;> grind

private theorem glueBlack_ok (u : Tree α) (a : α) (v w : Tree α) (c : α) (z m : Tree α)
    (hl : invh (B u a v)) (hr : invh (B w c z)) (eq : bh (B u a v) = bh (B w c z))
    (cl : invc (B u a v)) (cr : invc (B w c z)) (ih : ParentSpec v w m) :
    ParentSpec (B u a v) (B w c z) (glueBlack false u a m c z) := by
  unfold glueBlack
  split
  · simp [ParentSpec, invc2] at *; grind
  · rename_i h
    have e := (hl.1.trans ih.2.1.symm)
    have em := e.symm.trans ((Nat.succ.inj eq).trans hr.1)
    have cm := invc_of_black ih.2.2.1 (nonred h)
    obtain ⟨hb, eb, cb, cb'⟩ := baldL_ok u a (B m c z) hl.2.1
      ⟨em, ih.1, hr.2.2⟩ (congrArg Nat.succ e) (invc_weak cl.1) ⟨cm, cr.2⟩
    exact ⟨hb, eb.trans (congrArg Nat.succ e.symm), cb, fun _ => cb' rfl⟩

/-- Lemma 8.6 for the corrected join. -/
theorem join_ok (l r : Tree α) (hl : invh l) (hr : invh r) (eq : bh l = bh r)
    (cl : invc l) (cr : invc r) : ParentSpec l r (join l r) := by
  unfold join
  induction l, r using joinWith.induct with
  | case1 t =>
    rw [joinWith]; exact ⟨hr, eq.symm, invc_weak cr, fun _ => cr⟩
  | case2 t hn =>
    rw [joinWith]; swap; exact hn; exact ⟨hl, rfl, invc_weak cl, fun _ => cl⟩
  | case3 u a v w c z ih =>
    rw [joinWith]
    exact glueRed_ok u a v w c z _ hl hr eq cl cr
      (ih hl.2.2 hr.2.1 (hl.1.symm.trans eq) cl.2.2.2 cr.2.2.1)
  | case4 u a v w c z ih =>
    rw [joinWith]
    exact glueBlack_ok u a v w c z _ hl hr eq cl cr
      (ih hl.2.2 hr.2.1 (hl.1.symm.trans (Nat.succ.inj eq)) cl.2 cr.1)
  | case5 u a v w c z ih =>
    rw [joinWith]
    specialize ih hl hr.2.1 eq cl cr.2.2.1
    have cm := ih.2.2.2 ⟨rfl, cr.1⟩
    exact ⟨⟨ih.2.1.trans (eq.trans hr.1), ih.1, hr.2.2⟩, ih.2.1,
      ⟨cm, cr.2.2.2⟩, fun ⟨_, h⟩ => by simp at h⟩
  | case6 u a v w c z ih =>
    rw [joinWith]
    specialize ih hl.2.2 hr (hl.1.symm.trans eq) cl.2.2.2 cr
    have cm := ih.2.2.2 ⟨cl.2.1, rfl⟩
    exact ⟨⟨hl.1.trans ih.2.1.symm, hl.2.1, ih.1⟩, rfl,
      ⟨cl.2.2.1, cm⟩, fun ⟨h, _⟩ => by simp at h⟩

/-! Both deletion algorithms differ only when the root key matches. -/

variable [LinearOrder α]

def delWith (combine : Tree α → α → Tree α → Tree α) (x : α) : Tree α → Tree α
  | E => E
  | R l a r | B l a r =>
    if x < a then fixL l (delWith combine x l) a r
    else if a < x then fixR l a r (delWith combine x r)
    else combine l a r

abbrev del (x : α) := delWith replaceRoot x
abbrev delJoin (x : α) := delWith (fun l _ r => join l r) x

def delete (x : α) (t : Tree α) := paint Black (del x t)
def deleteJoin (x : α) (t : Tree α) := paint Black (delJoin x t)

theorem delWith_ok (combine : Tree α → α → Tree α → Tree α)
    (ok : ∀ l a r, invh l → invh r → bh l = bh r → invc l → invc r →
      ParentSpec l r (combine l a r)) (x : α) (t : Tree α) (hh : invh t) (hc : invc t) :
    DelSpec t (delWith combine x t) := by
  induction t with
  | E => simp [DelSpec, invc2, delWith]
  | R l a r il ir =>
    rw [delWith]
    apply ParentSpec.red _ hc
    split_ifs
    · exact fixL_ok _ _ _ _ hh.2.2 hc.2.2.2 hh.1 (il hh.2.1 hc.2.2.1) (by rintro rfl; rfl)
    · exact fixR_ok _ _ _ _ hh.2.1 hc.2.2.1 hh.1 (ir hh.2.2 hc.2.2.2) (by rintro rfl; rfl)
    · exact ok _ _ _ hh.2.1 hh.2.2 hh.1 hc.2.2.1 hc.2.2.2
  | B l a r il ir =>
    rw [delWith]
    apply ParentSpec.black
    split_ifs
    · exact fixL_ok _ _ _ _ hh.2.2 hc.2 hh.1 (il hh.2.1 hc.1) (by rintro rfl; rfl)
    · exact fixR_ok _ _ _ _ hh.2.1 hc.1 hh.1 (ir hh.2.2 hc.2) (by rintro rfl; rfl)
    · exact ok _ _ _ hh.2.1 hh.2.2 hh.1 hc.1 hc.2

/-- Lemma 8.2. -/
theorem del_ok (x : α) (t : Tree α) (hh : invh t) (hc : invc t) : DelSpec t (del x t) :=
  delWith_ok replaceRoot replaceRoot_ok x t hh hc

theorem delJoin_ok (x : α) (t : Tree α) (hh : invh t) (hc : invc t) :
    DelSpec t (delJoin x t) :=
  delWith_ok (fun l _ r => join l r) (fun l _ r => join_ok l r) x t hh hc

/-- Corollary 8.3. -/
theorem rbt_delete (x : α) (t : Tree α) (h : rbt t) : rbt (delete x t) := by
  have hd := del_ok x t h.2.1 h.1
  exact blacken (hd.2.2 h.2.2).2 hd.1

theorem rbt_deleteJoin (x : α) (t : Tree α) (h : rbt t) : rbt (deleteJoin x t) := by
  have hd := delJoin_ok x t h.2.1 h.1
  exact blacken (hd.2.2 h.2.2).2 hd.1

/-! ## 8.3. Exercise 8.3. Construction in linear time

Use a perfect black skeleton of height h and place m extra red nodes at its
bottom. The return value carries the unused suffix so that no sublist has to
be traversed to find a midpoint. No comparison or ordering of keys is needed.
-/

section Construction
variable {β : Type*}

def build : ℕ → ℕ → List β → Tree β × List β
  | 0, m, xs =>
    match m, xs with
    | _ + 1, a :: ys => (R E a E, ys)
    | _, _ => (E, xs)
  | h + 1, m, xs =>
    let left := build h (m / 2) xs
    match left.2 with
    | [] => (E, [])
    | a :: ys =>
      let right := build h (m - m / 2) ys
      (B left.1 a right.1, right.2)

theorem build_ok (h m : ℕ) (xs : List β) (hm : m ≤ 2 ^ h)
    (hx : 2 ^ h + m ≤ xs.length + 1) :
    let q := build h m xs
    inorder q.1 ++ q.2 = xs ∧ q.2.length + (2 ^ h + m) = xs.length + 1 ∧
      invc q.1 ∧ invh q.1 ∧ bh q.1 = h := by
  induction h generalizing m xs with
  | zero =>
    simp only [Nat.pow_zero] at hm hx
    cases m with
    | zero => simp [build]
    | succ k =>
      have : k = 0 := by omega
      subst k
      cases xs with
      | nil => simp at hx
      | cons a xs => simp [build]
  | succ h ih =>
    rw [Nat.pow_succ] at hm hx
    have ep : 0 < 2 ^ h := Nat.pow_pos (by decide)
    have il := ih (m / 2) xs (by omega) (by omega)
    dsimp only at il
    generalize ql : build h (m / 2) xs = left at il
    obtain ⟨iol, nl, cl, hl, bl⟩ := il
    cases he : left.2 with
    | nil => rw [he, List.length_nil] at nl; omega
    | cons a ys =>
      rw [he, List.length_cons] at nl
      rw [he] at iol
      have ir := ih (m - m / 2) ys (by omega) (by omega)
      dsimp only at ir
      obtain ⟨ior, nr, cr, hr, br⟩ := ir
      simp only [build, ql, he, inorder, List.append_assoc, List.cons_append, ior,
        iol, invc, invh, bh, bl, br, cl, cr, hl, hr, Nat.pow_succ]
      simp only [true_and, and_true]
      omega

def rbt_of_list (xs : List β) : Tree β :=
  let h := Nat.log 2 (xs.length + 1)
  paint Black (build h (xs.length + 1 - 2 ^ h) xs).1

theorem rbt_of_list_correct (xs : List β) :
    inorder (rbt_of_list xs) = xs ∧ rbt (rbt_of_list xs) := by
  let h := Nat.log 2 (xs.length + 1)
  have hlo : 2 ^ h ≤ xs.length + 1 := Nat.pow_log_le_self _ (by omega)
  have hhi : xs.length + 1 < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [Nat.pow_succ] at hhi
  have hh := build_ok h (xs.length + 1 - 2 ^ h) xs (by omega) (by omega)
  dsimp only at hh
  obtain ⟨hi, hn, hc, hb, _⟩ := hh
  have he : (build h (xs.length + 1 - 2 ^ h) xs).2 = [] := List.length_eq_zero_iff.mp (by omega)
  rw [he, List.append_nil] at hi
  exact ⟨(inorder_paint _ _).trans hi, blacken (invc_weak hc) hb⟩

/-- An upper bound on the number of calls to build. Each internal call makes
two subcalls except for the early exit on an insufficient input list. -/
def Tbuild : ℕ → ℕ
  | 0 => 1
  | h + 1 => 2 * Tbuild h + 1

theorem Tbuild_exact (h : ℕ) : Tbuild h + 1 = 2 * 2 ^ h := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Tbuild, Nat.pow_succ, Nat.mul_comm (2 ^ h)]; omega

/-- The initial length traversal plus one call step at each skeleton node.
Arithmetic and bit-length are unit operations in this cost model. -/
def TbuildList (xs : List β) : ℕ :=
  xs.length + 1 + Tbuild (Nat.log 2 (xs.length + 1)) + 1

theorem TbuildList_linear (xs : List β) : TbuildList xs ≤ 3 * xs.length + 3 := by
  unfold TbuildList
  have h := Tbuild_exact (Nat.log 2 (xs.length + 1))
  have p := Nat.pow_log_le_self 2 (show xs.length + 1 ≠ 0 by omega)
  omega

end Construction

end FunctionalAlgorithms.RedBlackTrees
