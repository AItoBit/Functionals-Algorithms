import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Functional Algorithms, Verified! — Chapter 7, 2-3 Trees

April 4, 2021 draft, pp. 81–89 and Appendix B.3. As in §7.2, the update
proofs focus on completeness. Section 7.3 also verifies the inorder traversal.
The number of internal nodes and the number of keys are different measures.
-/

namespace FunctionalAlgorithms.TwoThreeTrees

variable {α : Type*}

inductive Tree23 (α : Type*) where
  | leaf
  | node2 (l : Tree23 α) (a : α) (r : Tree23 α)
  | node3 (l : Tree23 α) (a : α) (m : Tree23 α) (b : α) (r : Tree23 α)
  deriving Repr

open Tree23

def size : Tree23 α → ℕ
  | leaf => 0
  | node2 l _ r => size l + size r + 1
  | node3 l _ m _ r => size l + size m + size r + 1

def height : Tree23 α → ℕ
  | leaf => 0
  | node2 l _ r => max (height l) (height r) + 1
  | node3 l _ m _ r => max (height l) (max (height m) (height r)) + 1

def complete : Tree23 α → Prop
  | leaf => True
  | node2 l _ r => height l = height r ∧ complete l ∧ complete r
  | node3 l _ m _ r =>
      height l = height m ∧ height m = height r ∧ complete l ∧ complete m ∧ complete r

def inorder : Tree23 α → List α
  | leaf => []
  | node2 l a r => inorder l ++ a :: inorder r
  | node3 l a m b r => inorder l ++ a :: (inorder m ++ b :: inorder r)

def AtHeight (t : Tree23 α) (n : ℕ) : Prop := complete t ∧ height t = n

variable {l m r t : Tree23 α} {a b : α} {n : ℕ}

theorem leaf_ok : AtHeight (leaf : Tree23 α) 0 := ⟨trivial, rfl⟩

theorem AtHeight.node₂ (hl : AtHeight l n) (hr : AtHeight r n) (a : α) :
    AtHeight (node2 l a r) (n + 1) :=
  ⟨⟨hl.2.trans hr.2.symm, hl.1, hr.1⟩, by simp [height, hl.2, hr.2]⟩

theorem AtHeight.node₃ (hl : AtHeight l n) (hm : AtHeight m n) (hr : AtHeight r n)
    (a b : α) : AtHeight (node3 l a m b r) (n + 1) :=
  ⟨⟨hl.2.trans hm.2.symm, hm.2.trans hr.2.symm, hl.1, hm.1, hr.1⟩,
    by simp [height, hl.2, hm.2, hr.2]⟩

theorem AtHeight.parts₂ (h : AtHeight (node2 l a r) n) :
    ∃ k, n = k + 1 ∧ AtHeight l k ∧ AtHeight r k := by
  obtain ⟨⟨e, hl, hr⟩, hn⟩ := h
  exact ⟨height r, by simp [← hn, height, e], ⟨hl, e⟩, ⟨hr, rfl⟩⟩

theorem AtHeight.parts₃ (h : AtHeight (node3 l a m b r) n) :
    ∃ k, n = k + 1 ∧ AtHeight l k ∧ AtHeight m k ∧ AtHeight r k := by
  obtain ⟨⟨e, f, hl, hm, hr⟩, hn⟩ := h
  exact ⟨height r, by simp [← hn, height, e, f], ⟨hl, e.trans f⟩, ⟨hm, f⟩, ⟨hr, rfl⟩⟩

theorem AtHeight.zero (h : AtHeight t 0) : t = leaf := by
  cases t <;> simp_all [AtHeight, height]

theorem height_lower_bound (ht : complete t) : 2 ^ height t ≤ size t + 1 := by
  induction t with
  | leaf => simp [size, height]
  | node2 l a r il ir =>
    obtain ⟨e, hl, hr⟩ := ht
    specialize il hl
    specialize ir hr
    rw [e] at il
    simp only [height, size, e, max_self, pow_succ]
    omega
  | node3 l a m b r il im ir =>
    obtain ⟨e, f, hl, hm, hr⟩ := ht
    specialize il hl
    specialize im hm
    rw [e, f] at il
    rw [f] at im
    simp only [height, size, e, f, max_self, pow_succ]
    omega

/-! ### Exercise 7.1 -/

def maxt : ℕ → Tree23 Unit
  | 0 => leaf
  | k + 1 => let s := maxt k; node3 s () s () s

theorem maxt_ok (k : ℕ) : AtHeight (maxt k) k := by
  induction k with
  | zero => exact leaf_ok
  | succ k ih => exact ih.node₃ ih ih () ()

theorem maxt_exact (k : ℕ) : 2 * size (maxt k) + 1 = 3 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [maxt, size, pow_succ]
    omega

theorem size_maxt (k : ℕ) : size (maxt k) = (3 ^ k - 1) / 2 := by
  have := maxt_exact k
  omega

theorem size_bound_aux (t : Tree23 α) : 2 * size t + 1 ≤ 3 ^ height t := by
  induction t with
  | leaf => simp [size, height]
  | node2 l a r il ir =>
    let k := max (height l) (height r)
    have h₁ : 2 * size l + 1 ≤ 3 ^ k := il.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have h₂ : 2 * size r + 1 ≤ 3 ^ k := ir.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    change 2 * (size l + size r + 1) + 1 ≤ 3 ^ (k + 1)
    rw [pow_succ]
    omega
  | node3 l a m b r il im ir =>
    let k := max (height l) (max (height m) (height r))
    have h₁ : 2 * size l + 1 ≤ 3 ^ k := il.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have h₂ : 2 * size m + 1 ≤ 3 ^ k :=
      im.trans (Nat.pow_le_pow_right (by decide) ((le_max_left _ _).trans (le_max_right _ _)))
    have h₃ : 2 * size r + 1 ≤ 3 ^ k :=
      ir.trans (Nat.pow_le_pow_right (by decide) ((le_max_right _ _).trans (le_max_right _ _)))
    change 2 * (size l + size m + size r + 1) + 1 ≤ 3 ^ (k + 1)
    rw [pow_succ]
    omega

theorem size_bound (t : Tree23 α) : size t ≤ (3 ^ height t - 1) / 2 := by
  have := size_bound_aux t
  omega

/-- With the printed node count, p. 82's informal existence claim fails at two.
The corresponding claim for the number of keys follows in §7.3. -/
theorem complete_size_ne_two (hc : complete t) : size t ≠ 2 := by
  intro he
  have h := height_lower_bound hc
  have hk : height t ≤ 1 := by
    by_contra! hgt
    have h4 : 2 ^ 2 ≤ 2 ^ height t := Nat.pow_le_pow_right (by decide) hgt
    omega
  have h3 : 3 ^ height t ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) hk
  have := size_bound_aux t
  omega

/-! ## 7.1  Search and insertion (Figure 7.1) -/

def isin [LinearOrder α] : Tree23 α → α → Bool
  | leaf, _ => false
  | node2 l a r, x => if x < a then isin l x else if x = a then true else isin r x
  | node3 l a m b r, x =>
    if x < a then isin l x else if x = a then true
    else if x < b then isin m x else if x = b then true else isin r x

inductive UpI (α : Type*) where
  | TI (t : Tree23 α)
  | OF (l : Tree23 α) (a : α) (r : Tree23 α)

open UpI

def treeI : UpI α → Tree23 α
  | TI t => t
  | OF l a r => node2 l a r

def hI : UpI α → ℕ
  | TI t => height t
  | OF l _ _ => height l

def GoodI : UpI α → ℕ → Prop
  | TI t, k => AtHeight t k
  | OF l _ r, k => AtHeight l k ∧ AtHeight r k

def ins [LinearOrder α] (x : α) : Tree23 α → UpI α
  | leaf => OF leaf x leaf
  | node2 l a r =>
    if x < a then
      match ins x l with
      | TI t => TI (node2 t a r)
      | OF u c v => TI (node3 u c v a r)
    else if x = a then TI (node2 l a r)
    else
      match ins x r with
      | TI t => TI (node2 l a t)
      | OF u c v => TI (node3 l a u c v)
  | node3 l a m b r =>
    if x < a then
      match ins x l with
      | TI t => TI (node3 t a m b r)
      | OF u c v => OF (node2 u c v) a (node2 m b r)
    else if x = a then TI (node3 l a m b r)
    else if x < b then
      match ins x m with
      | TI t => TI (node3 l a t b r)
      | OF u c v => OF (node2 l a u) c (node2 v b r)
    else if x = b then TI (node3 l a m b r)
    else
      match ins x r with
      | TI t => TI (node3 l a m b t)
      | OF u c v => OF (node2 l a m) b (node2 u c v)

def insert [LinearOrder α] (x : α) (t : Tree23 α) := treeI (ins x t)

theorem ins_ok [LinearOrder α] (x : α) (ht : AtHeight t n) : GoodI (ins x t) n := by
  induction t generalizing n with
  | leaf =>
    have hn : n = 0 := ht.2.symm
    subst n
    exact ⟨leaf_ok, leaf_ok⟩
  | node2 l a r il ir =>
    obtain ⟨k, rfl, hl, hr⟩ := ht.parts₂
    rw [ins]
    split_ifs
    · specialize il hl
      cases h : ins x l <;> rw [h] at il <;> simp only [GoodI] at il
      · exact il.node₂ hr _
      · exact il.1.node₃ il.2 hr _ _
    · exact ht
    · specialize ir hr
      cases h : ins x r <;> rw [h] at ir <;> simp only [GoodI] at ir
      · exact hl.node₂ ir _
      · exact hl.node₃ ir.1 ir.2 _ _
  | node3 l a m b r il im ir =>
    obtain ⟨k, rfl, hl, hm, hr⟩ := ht.parts₃
    rw [ins]
    split_ifs
    · specialize il hl
      cases h : ins x l <;> rw [h] at il <;> simp only [GoodI] at il
      · exact il.node₃ hm hr _ _
      · exact ⟨il.1.node₂ il.2 _, hm.node₂ hr _⟩
    · exact ht
    · specialize im hm
      cases h : ins x m <;> rw [h] at im <;> simp only [GoodI] at im
      · exact hl.node₃ im hr _ _
      · exact ⟨hl.node₂ im.1 _, im.2.node₂ hr _⟩
    · exact ht
    · specialize ir hr
      cases h : ins x r <;> rw [h] at ir <;> simp only [GoodI] at ir
      · exact hl.node₃ hm ir _ _
      · exact ⟨hl.node₂ hm _, ir.1.node₂ ir.2 _⟩

theorem complete_ins [LinearOrder α] (x : α) (ht : complete t) :
    complete (treeI (ins x t)) ∧ hI (ins x t) = height t := by
  have hi := ins_ok x (show AtHeight t (height t) from ⟨ht, rfl⟩)
  cases e : ins x t <;> rw [e] at hi <;> simp only [GoodI] at hi
  · exact hi
  · exact ⟨(hi.1.node₂ hi.2 _).1, hi.1.2⟩

theorem complete_insert [LinearOrder α] (x : α) (ht : complete t) :
    complete (insert x t) := (complete_ins x ht).1

/-! ## 7.1–7.2  Deletion and its completeness invariant

The final clauses of the repair functions totalize the omitted cases where
an underflow has a leaf as its sibling. The height invariant rules them out.
-/

inductive UpD (α : Type*) where
  | TD (t : Tree23 α)
  | UF (t : Tree23 α)

open UpD

def treeD : UpD α → Tree23 α
  | TD t | UF t => t

def hD : UpD α → ℕ
  | TD t => height t
  | UF t => height t + 1

def GoodD (d : UpD α) (k : ℕ) : Prop := complete (treeD d) ∧ hD d = k

def node21 : UpD α → α → Tree23 α → UpD α
  | TD l, a, r => TD (node2 l a r)
  | UF u, a, node2 v b w => UF (node3 u a v b w)
  | UF u, a, node3 v b w c z => TD (node2 (node2 u a v) b (node2 w c z))
  | UF u, a, leaf => TD (node2 u a leaf)

def node22 : Tree23 α → α → UpD α → UpD α
  | l, a, TD r => TD (node2 l a r)
  | node2 u b v, a, UF w => UF (node3 u b v a w)
  | node3 u b v c w, a, UF z => TD (node2 (node2 u b v) c (node2 w a z))
  | leaf, a, UF u => TD (node2 leaf a u)

def node31 : UpD α → α → Tree23 α → α → Tree23 α → UpD α
  | TD l, a, m, b, r => TD (node3 l a m b r)
  | UF u, a, node2 v b w, c, r => TD (node2 (node3 u a v b w) c r)
  | UF u, a, node3 v b w c z, d, r => TD (node3 (node2 u a v) b (node2 w c z) d r)
  | UF u, a, leaf, b, r => TD (node3 u a leaf b r)

def node32 : Tree23 α → α → UpD α → α → Tree23 α → UpD α
  | l, a, TD m, b, r => TD (node3 l a m b r)
  | l, a, UF u, b, node2 v c w => TD (node2 l a (node3 u b v c w))
  | l, a, UF u, b, node3 v c w d z => TD (node3 l a (node2 u b v) c (node2 w d z))
  | l, a, UF u, b, leaf => TD (node3 l a u b leaf)

def node33 : Tree23 α → α → Tree23 α → α → UpD α → UpD α
  | l, a, m, b, TD r => TD (node3 l a m b r)
  | l, a, node2 u b v, c, UF w => TD (node2 l a (node3 u b v c w))
  | l, a, node3 u b v c w, d, UF z => TD (node3 l a (node2 u b v) c (node2 w d z))
  | l, a, leaf, b, UF u => TD (node3 l a leaf b u)

variable {d : UpD α}

theorem GoodD.node21_ok (hd : GoodD d n) (hr : AtHeight r n) (a : α) :
    GoodD (node21 d a r) (n + 1) := by
  cases d with
  | TD u => exact AtHeight.node₂ (show AtHeight u n from hd) hr a
  | UF u =>
    obtain ⟨hu, rfl⟩ := hd
    have hu' : AtHeight u (height u) := ⟨hu, rfl⟩
    change AtHeight r (height u + 1) at hr
    cases r with
    | leaf => simp [AtHeight, height] at hr
    | node2 v b w =>
      obtain ⟨k, e, hv, hw⟩ := hr.parts₂
      cases Nat.succ.inj e
      exact ⟨(hu'.node₃ hv hw a b).1, congrArg Nat.succ (hu'.node₃ hv hw a b).2⟩
    | node3 v b w c z =>
      obtain ⟨k, e, hv, hw, hz⟩ := hr.parts₃
      cases Nat.succ.inj e
      exact (hu'.node₂ hv a).node₂ (hw.node₂ hz c) b

theorem node22_ok (hl : AtHeight l n) (hd : GoodD d n) (a : α) :
    GoodD (node22 l a d) (n + 1) := by
  cases d with
  | TD u => rw [node22]; exact hl.node₂ (show AtHeight u n from hd) a
  | UF u =>
    obtain ⟨hu, rfl⟩ := hd
    have hu' : AtHeight u (height u) := ⟨hu, rfl⟩
    change AtHeight l (height u + 1) at hl
    cases l with
    | leaf => simp [AtHeight, height] at hl
    | node2 v b w =>
      obtain ⟨k, e, hv, hw⟩ := hl.parts₂
      cases Nat.succ.inj e
      exact ⟨(hv.node₃ hw hu' b a).1, congrArg Nat.succ (hv.node₃ hw hu' b a).2⟩
    | node3 v b w c z =>
      obtain ⟨k, e, hv, hw, hz⟩ := hl.parts₃
      cases Nat.succ.inj e
      exact (hv.node₂ hw b).node₂ (hz.node₂ hu' a) c

theorem GoodD.node31_ok (hd : GoodD d n) (hm : AtHeight m n) (hr : AtHeight r n)
    (a b : α) : GoodD (node31 d a m b r) (n + 1) := by
  cases d with
  | TD u => exact AtHeight.node₃ (show AtHeight u n from hd) hm hr a b
  | UF u =>
    obtain ⟨hu, rfl⟩ := hd
    have hu' : AtHeight u (height u) := ⟨hu, rfl⟩
    change AtHeight m (height u + 1) at hm
    cases m with
    | leaf => simp [AtHeight, height] at hm
    | node2 v c w =>
      obtain ⟨k, e, hv, hw⟩ := hm.parts₂
      cases Nat.succ.inj e
      exact (hu'.node₃ hv hw a c).node₂ hr b
    | node3 v c w e z =>
      obtain ⟨k, eq, hv, hw, hz⟩ := hm.parts₃
      cases Nat.succ.inj eq
      exact (hu'.node₂ hv a).node₃ (hw.node₂ hz e) hr c b

theorem node32_ok (hl : AtHeight l n) (hd : GoodD d n) (hr : AtHeight r n)
    (a b : α) : GoodD (node32 l a d b r) (n + 1) := by
  cases d with
  | TD u => exact hl.node₃ (show AtHeight u n from hd) hr a b
  | UF u =>
    obtain ⟨hu, rfl⟩ := hd
    have hu' : AtHeight u (height u) := ⟨hu, rfl⟩
    change AtHeight r (height u + 1) at hr
    cases r with
    | leaf => simp [AtHeight, height] at hr
    | node2 v c w =>
      obtain ⟨k, e, hv, hw⟩ := hr.parts₂
      cases Nat.succ.inj e
      exact hl.node₂ (hu'.node₃ hv hw b c) a
    | node3 v c w e z =>
      obtain ⟨k, eq, hv, hw, hz⟩ := hr.parts₃
      cases Nat.succ.inj eq
      exact hl.node₃ (hu'.node₂ hv b) (hw.node₂ hz e) a c

theorem node33_ok (hl : AtHeight l n) (hm : AtHeight m n) (hd : GoodD d n)
    (a b : α) : GoodD (node33 l a m b d) (n + 1) := by
  cases d with
  | TD u => rw [node33]; exact hl.node₃ hm (show AtHeight u n from hd) a b
  | UF u =>
    obtain ⟨hu, rfl⟩ := hd
    have hu' : AtHeight u (height u) := ⟨hu, rfl⟩
    change AtHeight m (height u + 1) at hm
    cases m with
    | leaf => simp [AtHeight, height] at hm
    | node2 v c w =>
      obtain ⟨k, e, hv, hw⟩ := hm.parts₂
      cases Nat.succ.inj e
      exact hl.node₂ (hv.node₃ hw hu' c b) a
    | node3 v c w e z =>
      obtain ⟨k, eq, hv, hw, hz⟩ := hm.parts₃
      cases Nat.succ.inj eq
      exact hl.node₃ (hv.node₂ hw c) (hz.node₂ hu' b) a e

/-! The adjusted-height identities also hold without completeness. -/

theorem node21_height (hr : 0 < height r) :
    hD (node21 d a r) = max (hD d) (height r) + 1 := by
  cases d <;> cases r <;> simp only [node21, height, hD] at * <;> omega

theorem node22_height (hl : 0 < height l) :
    hD (node22 l a d) = max (height l) (hD d) + 1 := by
  cases d <;> cases l <;> simp only [node22, height, hD] at * <;> omega

theorem node31_height (hm : 0 < height m) :
    hD (node31 d a m b r) = max (hD d) (max (height m) (height r)) + 1 := by
  cases d <;> cases m <;> simp only [node31, height, hD] at * <;> omega

theorem node32_height (hr : 0 < height r) :
    hD (node32 l a d b r) = max (height l) (max (hD d) (height r)) + 1 := by
  cases d <;> cases r <;> simp only [node32, height, hD] at * <;> omega

theorem node33_height (hm : 0 < height m) :
    hD (node33 l a m b d) = max (height l) (max (height m) (hD d)) + 1 := by
  cases d <;> cases m <;> simp only [node33, height, hD] at * <;> omega

end FunctionalAlgorithms.TwoThreeTrees

namespace FunctionalAlgorithms.TwoThreeTrees
variable {α : Type*} {l m r t : Tree23 α} {a b : α} {n : ℕ}
open Tree23 UpD

def isLeaf : Tree23 α → Bool
  | leaf => true
  | _ => false

theorem AtHeight.not_leaf (h : AtHeight t (n + 1)) : isLeaf t = false := by
  cases t <;> simp_all [AtHeight, height, isLeaf]

/-- The extra argument supplies a value only on the unspecified empty input.
Every call used in the proof is on a positive-height subtree. -/
def split_min (fallback : α) : Tree23 α → α × UpD α
  | leaf => (fallback, TD leaf)
  | node2 l a r =>
    if isLeaf l && isLeaf r then (a, UF leaf)
    else
      let p := split_min fallback l
      (p.1, node21 p.2 a r)
  | node3 l a m b r =>
    if isLeaf l && isLeaf m && isLeaf r then (a, TD (node2 leaf b leaf))
    else
      let p := split_min fallback l
      (p.1, node31 p.2 a m b r)

theorem split_min_ok (u : α) (ht : AtHeight t n) (hn : 0 < n) :
    GoodD (split_min u t).2 n := by
  induction t generalizing n with
  | leaf => simp [AtHeight, height] at ht; omega
  | node2 l a r il ir =>
    obtain ⟨k, rfl, hl, hr⟩ := ht.parts₂
    cases k with
    | zero =>
      rw [hl.zero, hr.zero]
      exact ⟨trivial, rfl⟩
    | succ k =>
      simp only [split_min, hl.not_leaf, Bool.false_and, Bool.false_eq_true, if_false]
      exact (il hl (Nat.succ_pos _)).node21_ok hr a
  | node3 l a m b r il im ir =>
    obtain ⟨k, rfl, hl, hm, hr⟩ := ht.parts₃
    cases k with
    | zero =>
      rw [hl.zero, hm.zero, hr.zero]
      exact leaf_ok.node₂ leaf_ok b
    | succ k =>
      simp only [split_min, hl.not_leaf, Bool.false_and, Bool.false_eq_true, if_false]
      exact (il hl (Nat.succ_pos _)).node31_ok hm hr a b

theorem split_min_complete (u x : α) (d : UpD α) (he : split_min u t = (x, d))
    (ht : complete t) (hn : 0 < height t) :
    complete (treeD d) ∧ hD d = height t := by
  have hd := split_min_ok u (show AtHeight t (height t) from ⟨ht, rfl⟩) hn
  rw [he] at hd
  exact hd

def del [LinearOrder α] (x : α) : Tree23 α → UpD α
  | leaf => TD leaf
  | node2 l a r =>
    if isLeaf l && isLeaf r then
      if x = a then UF leaf else TD (node2 leaf a leaf)
    else if x < a then node21 (del x l) a r
    else if x = a then
      let p := split_min a r
      node22 l p.1 p.2
    else node22 l a (del x r)
  | node3 l a m b r =>
    if isLeaf l && isLeaf m && isLeaf r then
      TD (if x = a then node2 leaf b leaf
          else if x = b then node2 leaf a leaf else node3 leaf a leaf b leaf)
    else if x < a then node31 (del x l) a m b r
    else if x = a then
      let p := split_min a m
      node32 l p.1 p.2 b r
    else if x < b then node32 l a (del x m) b r
    else if x = b then
      let p := split_min b r
      node33 l a m p.1 p.2
    else node33 l a m b (del x r)

def delete [LinearOrder α] (x : α) (t : Tree23 α) := treeD (del x t)

theorem del_ok [LinearOrder α] (x : α) (ht : AtHeight t n) : GoodD (del x t) n := by
  induction t generalizing n with
  | leaf => exact ht
  | node2 l a r il ir =>
    obtain ⟨k, rfl, hl, hr⟩ := ht.parts₂
    cases k with
    | zero =>
      rw [hl.zero, hr.zero, del]
      simp only [isLeaf, Bool.and_self, if_true]
      split
      · exact ⟨trivial, rfl⟩
      · exact leaf_ok.node₂ leaf_ok a
    | succ k =>
      simp only [del, hl.not_leaf, Bool.false_and, Bool.false_eq_true, if_false]
      split_ifs
      · exact (il hl).node21_ok hr a
      · exact node22_ok hl (split_min_ok a hr (Nat.succ_pos _)) _
      · exact node22_ok hl (ir hr) a
  | node3 l a m b r il im ir =>
    obtain ⟨k, rfl, hl, hm, hr⟩ := ht.parts₃
    cases k with
    | zero =>
      rw [hl.zero, hm.zero, hr.zero, del]
      simp only [isLeaf, Bool.and_self, if_true]
      split_ifs
      · exact leaf_ok.node₂ leaf_ok b
      · exact leaf_ok.node₂ leaf_ok a
      · exact leaf_ok.node₃ leaf_ok leaf_ok a b
    | succ k =>
      simp only [del, hl.not_leaf, Bool.false_and, Bool.false_eq_true, if_false]
      split_ifs
      · exact (il hl).node31_ok hm hr a b
      · exact node32_ok hl (split_min_ok a hm (Nat.succ_pos _)) hr _ b
      · exact node32_ok hl (im hm) hr a b
      · exact node33_ok hl hm (split_min_ok b hr (Nat.succ_pos _)) a _
      · exact node33_ok hl hm (ir hr) a b

theorem complete_del [LinearOrder α] (x : α) (ht : complete t) :
    complete (treeD (del x t)) ∧ hD (del x t) = height t :=
  del_ok x (show AtHeight t (height t) from ⟨ht, rfl⟩)

theorem complete_delete [LinearOrder α] (x : α) (ht : complete t) :
    complete (delete x t) := (complete_del x ht).1

end FunctionalAlgorithms.TwoThreeTrees

namespace FunctionalAlgorithms.TwoThreeTrees

/-! ### 7.3  Why individual logarithmic insertions add up to order n log n -/

theorem pow_le_factorial_sq (n : ℕ) : n ^ n ≤ n.factorial ^ 2 := by
  calc
    n ^ n = ∏ _i ∈ Finset.range n, n := by simp
    _ ≤ ∏ i ∈ Finset.range n, (i + 1) * (n - 1 - i + 1) := by
      apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have e : n = (n - 1 - i) + i + 1 := by omega
      nlinarith
    _ = n.factorial ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_range_reflect (fun j => j + 1),
          ← Nat.factorial_eq_prod_range_add_one, sq]

theorem sum_lg (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.logb 2 ((i : ℝ) + 1)) = Real.logb 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
        Real.logb_mul (by positivity) (by exact_mod_cast (Nat.factorial_pos n).ne'), add_comm]

theorem lg_factorial_bounds (n : ℕ) :
    (n : ℝ) * Real.logb 2 n / 2 ≤ Real.logb 2 n.factorial ∧
    Real.logb 2 n.factorial ≤ (n : ℝ) * Real.logb 2 n := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hl := Real.logb_le_logb_of_le (b := 2) (by norm_num) (pow_pos hp n)
    (show (n : ℝ)^n ≤ (n.factorial : ℝ)^2 by exact_mod_cast pow_le_factorial_sq n)
  have hu := Real.logb_le_logb_of_le (b := 2) (by norm_num) hf
    (show (n.factorial : ℝ) ≤ (n : ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
  rw [Real.logb_pow, Real.logb_pow] at hl
  rw [Real.logb_pow] at hu
  norm_num at hl
  exact ⟨by linarith, hu⟩

end FunctionalAlgorithms.TwoThreeTrees

namespace FunctionalAlgorithms.TwoThreeTrees
variable {α : Type*}
open Tree23

/-! ## 7.3  Bottom-up conversion from an arbitrary list -/

inductive Tree23s (α : Type*) where
  | T (t : Tree23 α)
  | TTs (t : Tree23 α) (a : α) (ts : Tree23s α)
  deriving Repr

open Tree23s

def len : Tree23s α → ℕ
  | T _ => 1
  | TTs _ _ ts => len ts + 1

def trees : Tree23s α → Set (Tree23 α)
  | T t => {t}
  | TTs t _ ts => {t} ∪ trees ts

def inorder2 : Tree23s α → List α
  | T t => inorder t
  | TTs t a ts => inorder t ++ a :: inorder2 ts

def not_T (ts : Tree23s α) : Prop := ∀ t, ts ≠ T t

theorem not_T_cons (t : Tree23 α) (a : α) (ts : Tree23s α) : not_T (TTs t a ts) :=
  by intro u h; cases h

def join_adj : Tree23s α → Tree23s α
  | T t => T t
  | TTs l a (T r) => T (node2 l a r)
  | TTs l a (TTs m b (T r)) => T (node3 l a m b r)
  | TTs l a (TTs r b ts@(TTs _ _ _)) => TTs (node2 l a r) b (join_adj ts)

def Tjoin_adj : Tree23s α → ℕ
  | T _ => 0
  | TTs _ _ (T _) => 1
  | TTs _ _ (TTs _ _ (T _)) => 1
  | TTs _ _ (TTs _ _ ts@(TTs _ _ _)) => Tjoin_adj ts + 1

theorem len_pos (ts : Tree23s α) : 0 < len ts := by
  cases ts <;> simp [len]

/-- Equations (7.1) and (7.2), strengthened to equalities on the specified domain. -/
theorem join_adj_counts (ts : Tree23s α) (h : not_T ts) :
    len (join_adj ts) = len ts / 2 ∧ Tjoin_adj ts = len ts / 2 := by
  induction ts using join_adj.induct with
  | case1 t => exact (h t rfl).elim
  | case2 | case3 => simp [len, join_adj, Tjoin_adj]
  | case4 _ _ _ _ _ _ _ ih =>
    specialize ih (not_T_cons _ _ _)
    simp only [join_adj, len, Tjoin_adj] at *
    omega

theorem len_join_adj_lt (ts : Tree23s α) (h : not_T ts) : len (join_adj ts) < len ts := by
  rw [(join_adj_counts ts h).1]
  have := len_pos ts
  omega

def join_all : Tree23s α → Tree23 α
  | T t => t
  | TTs t a ts => join_all (join_adj (TTs t a ts))
termination_by ts => len ts
decreasing_by exact len_join_adj_lt _ (not_T_cons _ _ _)

def leaves : List α → Tree23s α
  | [] => T leaf
  | x :: xs => TTs leaf x (leaves xs)

def tree23_of_list (xs : List α) := join_all (leaves xs)

theorem inorder2_join_adj (ts : Tree23s α) : inorder2 (join_adj ts) = inorder2 ts := by
  induction ts using join_adj.induct <;> simp_all [join_adj, inorder2, inorder]

theorem inorder_join_all (ts : Tree23s α) : inorder (join_all ts) = inorder2 ts := by
  induction ts using join_all.induct with
  | case1 t => rw [join_all, inorder2]
  | case2 _ _ _ ih => rw [join_all, ih, inorder2_join_adj]

theorem inorder2_leaves (xs : List α) : inorder2 (leaves xs) = xs := by
  induction xs <;> simp [leaves, inorder2, inorder, *]

theorem inorder_tree23_of_list (xs : List α) : inorder (tree23_of_list xs) = xs := by
  rw [tree23_of_list, inorder_join_all, inorder2_leaves]

def Uniform (ts : Tree23s α) (n : ℕ) : Prop := ∀ t ∈ trees ts, AtHeight t n

variable {l : Tree23 α} {a : α} {ts : Tree23s α} {n : ℕ}

theorem uniform_single : Uniform (T l) n ↔ AtHeight l n := by simp [Uniform, trees]

theorem uniform_cons : Uniform (TTs l a ts) n ↔ AtHeight l n ∧ Uniform ts n := by
  simp [Uniform, trees]

theorem uniform_join_adj (h : not_T ts) (u : Uniform ts n) :
    Uniform (join_adj ts) (n + 1) := by
  induction ts using join_adj.induct with
  | case1 t => exact (h t rfl).elim
  | case2 =>
    simp only [join_adj, uniform_cons, uniform_single] at u ⊢
    exact u.1.node₂ u.2 _
  | case3 =>
    simp only [join_adj, uniform_cons, uniform_single] at u ⊢
    exact u.1.node₃ u.2.1 u.2.2 _ _
  | case4 _ _ _ _ _ _ _ ih =>
    obtain ⟨hl, ur⟩ := uniform_cons.mp u
    obtain ⟨hr, us⟩ := uniform_cons.mp ur
    rw [join_adj, uniform_cons]
    exact ⟨hl.node₂ hr _, ih (not_T_cons _ _ _) us⟩

theorem complete_join_all (u : Uniform ts n) : complete (join_all ts) := by
  induction ts using join_all.induct generalizing n with
  | case1 t => rw [join_all]; exact (uniform_single.mp u).1
  | case2 _ _ _ ih =>
    rw [join_all]
    exact ih (uniform_join_adj (not_T_cons _ _ _) u)

theorem uniform_leaves (xs : List α) : Uniform (leaves xs) 0 := by
  induction xs with
  | nil => exact uniform_single.mpr leaf_ok
  | cons x xs ih => exact uniform_cons.mpr ⟨leaf_ok, ih⟩

theorem complete_tree23_of_list (xs : List α) : complete (tree23_of_list xs) :=
  complete_join_all (uniform_leaves xs)

theorem exists_complete_with_keys (k : ℕ) :
    ∃ t : Tree23 Unit, complete t ∧ (inorder t).length = k := by
  refine ⟨tree23_of_list (List.replicate k ()), complete_tree23_of_list _, ?_⟩
  rw [inorder_tree23_of_list, List.length_replicate]

/-! ### 7.3.2  Cost of conversion

Appendix B.3 repeats the adjacent pass equations. We use the recurrence on
p. 89 for the full loop, counting one step in each base case.
-/

def Tjoin_all : Tree23s α → ℕ
  | T _ => 1
  | TTs t a ts => Tjoin_adj (TTs t a ts) + Tjoin_all (join_adj (TTs t a ts)) + 1
termination_by ts => len ts
decreasing_by exact len_join_adj_lt _ (not_T_cons _ _ _)

def Tleaves : List α → ℕ
  | [] => 1
  | _ :: xs => Tleaves xs + 1

def Ttree23_of_list (xs : List α) := Tleaves xs + Tjoin_all (leaves xs) + 1

theorem Tjoin_all_bound (ts : Tree23s α) : Tjoin_all ts ≤ 2 * len ts := by
  induction ts using join_all.induct with
  | case1 t => simp [Tjoin_all, len]
  | case2 l a ts ih =>
    obtain ⟨e, f⟩ := join_adj_counts _ (not_T_cons l a ts)
    have := len_pos (TTs l a ts)
    rw [Tjoin_all, f]
    omega

theorem leaves_counts (xs : List α) :
    len (leaves xs) = xs.length + 1 ∧ Tleaves xs = xs.length + 1 := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih => simp [leaves, Tleaves, len, ih]

theorem Ttree23_of_list_bound (xs : List α) : Ttree23_of_list xs ≤ 3 * xs.length + 4 := by
  have h := Tjoin_all_bound (leaves xs)
  rw [(leaves_counts xs).1] at h
  rw [Ttree23_of_list, (leaves_counts xs).2]
  omega

end FunctionalAlgorithms.TwoThreeTrees
