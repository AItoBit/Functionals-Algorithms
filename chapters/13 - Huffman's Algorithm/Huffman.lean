import Mathlib.Data.List.Sort
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chapter 13. Huffman's algorithm

Weights are natural numbers, including zero. The implementation compares the
cached root weights, while the specification computes actual weights from
the leaves. Optimality is proved by exchanging entries in a finite list
of weights and code lengths and using the integer Kraft equality.
-/

namespace FunctionalAlgorithms.Huffman

inductive Tree (α : Type*) where
  | leaf (w : ℕ) (a : α)
  | node (w : ℕ) (l r : Tree α)
  deriving DecidableEq, Repr

open Tree
variable {α : Type*}

def cachedWeight : Tree α → ℕ
  | leaf w _ | node w _ _ => w

def uniteTrees (l r : Tree α) := node (cachedWeight l + cachedWeight r) l r

def byWeight (l r : Tree α) : Prop := cachedWeight l ≤ cachedWeight r

instance : DecidableRel (@byWeight α) := fun a b => inferInstanceAs (Decidable (cachedWeight a ≤ cachedWeight b))
instance : IsTotal (Tree α) byWeight := ⟨fun _ _ => le_total _ _⟩
instance : IsTrans (Tree α) byWeight := ⟨fun _ _ _ h₁ h₂ => le_trans h₁ h₂⟩

abbrev sortedByWeight (ts : List (Tree α)) := ts.Pairwise byWeight

def insortTree (t : Tree α) (ts : List (Tree α)) := List.orderedInsert byWeight t ts

theorem insortTree_cons (u t : Tree α) (ts : List (Tree α)) :
    insortTree u (t :: ts) =
      if cachedWeight u ≤ cachedWeight t then u :: t :: ts else t :: insortTree u ts := rfl

theorem insortTree_perm (t : Tree α) (ts : List (Tree α)) :
    (insortTree t ts).Perm (t :: ts) := List.perm_orderedInsert _ _ _

theorem insortTree_sorted (t : Tree α) {ts : List (Tree α)} (h : sortedByWeight ts) :
    sortedByWeight (insortTree t ts) := List.Sorted.orderedInsert _ _ h

theorem insort_shorter (l r : Tree α) (ts : List (Tree α)) :
    (insortTree (uniteTrees l r) ts).length < (l :: r :: ts).length := by
  rw [(insortTree_perm _ _).length_eq]
  simp

/-- Only the empty forest uses a default value, outside the specification. -/
def huffman [Inhabited α] : List (Tree α) → Tree α
  | [] => leaf 0 default
  | [t] => t
  | l :: r :: ts => huffman (insortTree (uniteTrees l r) ts)
termination_by ts => ts.length
decreasing_by exact insort_shorter _ _ _

def height : Tree α → ℕ
  | leaf _ _ => 0
  | node _ l r => max (height l) (height r) + 1

def heightF : List (Tree α) → ℕ
  | [] => 0
  | t :: ts => max (height t) (heightF ts)

def weight : Tree α → ℕ
  | leaf w _ => w
  | node _ l r => weight l + weight r

def cost : Tree α → ℕ
  | leaf _ _ => 0
  | node _ l r => weight l + cost l + weight r + cost r

def leaves : Tree α → List (α × ℕ)
  | leaf w a => [(a,w)]
  | node _ l r => leaves l ++ leaves r

def forestLeaves (ts : List (Tree α)) := ts.flatMap leaves

def alphabet (t : Tree α) : Set α := {a | a ∈ (leaves t).map Prod.fst}
def alphabetF (ts : List (Tree α)) : Set α := {a | a ∈ (forestLeaves ts).map Prod.fst}
def consistent (t : Tree α) := ((leaves t).map Prod.fst).Nodup
def consistentF (ts : List (Tree α)) := ((forestLeaves ts).map Prod.fst).Nodup

theorem alphabet_node (w : ℕ) (l r : Tree α) :
    alphabet (node w l r) = alphabet l ∪ alphabet r := by
  ext a
  simp [alphabet, leaves]

theorem consistent_node (w : ℕ) (l r : Tree α) :
    consistent (node w l r) ↔
      (∀ a ∈ alphabet l, a ∉ alphabet r) ∧ consistent l ∧ consistent r := by
  unfold consistent
  rw [leaves, List.map_append, List.nodup_append]
  constructor
  · exact fun ⟨hl,hr,hd⟩ => ⟨fun a ha h => hd a ha a h rfl,hl,hr⟩
  · exact fun ⟨hd,hl,hr⟩ => ⟨hl,hr,fun a ha b hb e => hd a ha (e.symm ▸ hb)⟩

section Labels
variable [DecidableEq α]

def inTree (a : α) (t : Tree α) : Bool := (leaves t).any fun p => p.1 == a

theorem inTree_iff (a : α) (t : Tree α) : inTree a t = true ↔ a ∈ alphabet t := by
  simp [inTree, alphabet]

def depth : Tree α → α → ℕ
  | leaf _ _, _ => 0
  | node _ l r, a =>
    if inTree a l then depth l a + 1 else if inTree a r then depth r a + 1 else 0

def frequency (ps : List (α × ℕ)) (a : α) : ℕ :=
  (ps.map fun p => if p.1 = a then p.2 else 0).sum

def freq (t : Tree α) := frequency (leaves t)
def freqF (ts : List (Tree α)) := frequency (forestLeaves ts)

theorem freq_leaf (w : ℕ) (a b : α) :
    freq (leaf w a) b = if b = a then w else 0 := by
  simp [freq, leaves, frequency, eq_comm]

theorem freq_node (w : ℕ) (l r : Tree α) (a : α) :
    freq (node w l r) a = freq l a + freq r a := by
  simp [freq, leaves, frequency]

def optimum (t : Tree α) : Prop :=
  ∀ u, consistent u → alphabet t = alphabet u → freq t = freq u → cost t ≤ cost u

theorem frequency_absent {ps : List (α × ℕ)} {a : α} (ha : a ∉ ps.map Prod.fst) :
    frequency ps a = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at ha
    simpa [frequency, Ne.symm ha.1] using ih ha.2

theorem frequency_mem {ps : List (α × ℕ)} {a : α} {w : ℕ}
    (hn : (ps.map Prod.fst).Nodup) (h : (a,w) ∈ ps) : frequency ps a = w := by
  induction ps with
  | nil => cases h
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h with e|h
    · subst p
      have hh := frequency_absent hn.1
      simp only [frequency, List.map_cons, List.sum_cons, if_true] at hh ⊢
      omega
    · have hpa : p.1 ≠ a := by
        intro e
        exact hn.1 (e.symm ▸ List.mem_map.mpr ⟨(a,w),h,rfl⟩)
      simpa [frequency, hpa] using ih hn.2 h

theorem leaf_iff {t : Tree α} (ht : consistent t) (a : α) (w : ℕ) :
    (a,w) ∈ leaves t ↔ a ∈ alphabet t ∧ freq t a = w := by
  constructor
  · exact fun h => ⟨List.mem_map.mpr ⟨_,h,rfl⟩, frequency_mem ht h⟩
  · rintro ⟨ha,rfl⟩
    obtain ⟨⟨b,v⟩,h,e⟩ := List.mem_map.mp ha
    change b = a at e
    subst b
    change (a,frequency (leaves t) a) ∈ _
    rw [frequency_mem ht h]
    exact h

theorem comparable_leaves {t u : Tree α} (ht : consistent t) (hu : consistent u)
    (ha : alphabet t = alphabet u) (hf : freq t = freq u) : (leaves t).Perm (leaves u) := by
  apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ ht) (List.Nodup.of_map _ hu)).mpr
  rintro ⟨a,w⟩
  rw [leaf_iff ht, leaf_iff hu, ha, hf]

omit [DecidableEq α] in
theorem huffman_leaves [Inhabited α] (ts : List (Tree α)) (h : ts ≠ []) :
    (leaves (huffman ts)).Perm (forestLeaves ts) := by
  match ts with
  | [] => contradiction
  | [t] => simp [huffman, forestLeaves]
  | l :: r :: ts =>
    rw [huffman]
    have hp := insortTree_perm (uniteTrees l r) ts
    have hn : insortTree (uniteTrees l r) ts ≠ [] :=
      List.length_pos_iff.mp (by rw [hp.length_eq]; simp)
    refine (huffman_leaves _ hn).trans ?_
    have hflat : (forestLeaves (insortTree (uniteTrees l r) ts)).Perm
        (forestLeaves (uniteTrees l r :: ts)) := hp.flatMap (fun _ _ => .refl _)
    simpa [forestLeaves, uniteTrees, leaves] using hflat
termination_by ts.length
decreasing_by exact insort_shorter _ _ _

omit [DecidableEq α] in
theorem huffman_alphabet [Inhabited α] {ts : List (Tree α)} (h : ts ≠ []) :
    alphabet (huffman ts) = alphabetF ts :=
  Set.ext fun _ => ((huffman_leaves ts h).map Prod.fst).mem_iff

omit [DecidableEq α] in
theorem huffman_consistent [Inhabited α] {ts : List (Tree α)} (hc : consistentF ts)
    (h : ts ≠ []) : consistent (huffman ts) :=
  ((huffman_leaves ts h).map Prod.fst).nodup_iff.mpr hc

theorem huffman_freq [Inhabited α] {ts : List (Tree α)} (h : ts ≠ []) :
    freq (huffman ts) = freqF ts :=
  funext fun a => ((huffman_leaves ts h).map (fun (p : α × ℕ) => if p.1 = a then p.2 else 0)).sum_eq

end Labels

/-! ## Exchange and contraction in a table of weights and depths

For a fixed height D the entry (w,r) has weight w and depth D−r.
A full tree uses exactly 2^D units of capacity. Exchanging two entries
means exchanging the residual heights, leaving their weights in place.
This proof only distinguishes positions. Equal weights and aliases never
require comparing or choosing fresh alphabet symbols.
-/
namespace Plan

abbrev Table := List (ℕ × ℕ)
def capacity (ps : Table) := (ps.map (fun p => 2^p.2 : ℕ × ℕ → ℕ)).sum
def price (D : ℕ) (ps : Table) := (ps.map (fun p => p.1 * (D - p.2))).sum

theorem capacity_cons (p : ℕ × ℕ) (ps : Table) :
    capacity (p :: ps) = 2^p.2 + capacity ps := rfl
theorem price_cons (D : ℕ) (p : ℕ × ℕ) (ps : Table) :
    price D (p :: ps) = p.1 * (D - p.2) + price D ps := rfl

theorem capacity_perm {ps qs : Table} (h : ps.Perm qs) : capacity ps = capacity qs :=
  (h.map (fun p : ℕ × ℕ => 2^p.2 : ℕ × ℕ → ℕ)).sum_eq
theorem price_perm (D : ℕ) {ps qs : Table} (h : ps.Perm qs) :
    price D ps = price D qs :=
  (h.map (fun p : ℕ × ℕ => p.1 * (D - p.2))).sum_eq

def table : ℕ → Tree α → Table
  | d, leaf w _ => [(w,d)]
  | d, node _ l r => table (d-1) l ++ table (d-1) r

theorem table_weights (D : ℕ) (t : Tree α) :
    (table D t).map Prod.fst = (leaves t).map Prod.snd := by
  induction t generalizing D with
  | leaf => rfl
  | node _ l r hl hr => simp [table, leaves, hl, hr]

/-- Integer form of the Kraft equality for full binary trees. -/
theorem kraft (t : Tree α) {D : ℕ} (h : height t ≤ D) : capacity (table D t) = 2^D := by
  induction t generalizing D with
  | leaf => simp [table, capacity]
  | node _ l r hl hr =>
    rw [height] at h
    cases D with
    | zero => omega
    | succ D =>
      specialize hl (show height l ≤ D by omega)
      specialize hr (show height r ≤ D by omega)
      rw [table, Nat.succ_sub_one, pow_succ]
      simp only [capacity, List.map_append, List.sum_append] at *
      omega

theorem table_price (t : Tree α) {D : ℕ} (h : height t ≤ D) (k : ℕ) :
    price (D+k) (table D t) = cost t + weight t * k := by
  induction t generalizing D k with
  | leaf => simp [price, table, cost, weight]
  | node _ l r hl hr =>
    rw [height] at h
    cases D with
    | zero => omega
    | succ D =>
      specialize hl (show height l ≤ D by omega) (k+1)
      specialize hr (show height r ≤ D by omega) (k+1)
      rw [table, Nat.succ_sub_one, Nat.succ_add, Nat.succ_eq_add_one, cost, weight]
      simp only [price, List.map_append, List.sum_append] at *
      rw [add_assoc D k 1, hl, hr]
      ring

private theorem to_front {β : Type*} {x : β} {l : List β} (hx : x ∈ l) :
    ∃ ys, l.Perm (x :: ys) := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hx
  exact ⟨_,List.perm_middle⟩

/-- Exchange lemma. A least weight can occupy a deepest position without
raising the cost. The remaining residual heights are preserved as a multiset. -/
theorem place (D w r : ℕ) (ps : Table)
    (hw : w ∈ ps.map Prod.fst) (hr : r ∈ ps.map Prod.snd)
    (hwmin : ∀ a ∈ ps.map Prod.fst, w ≤ a) (hrmin : ∀ b ∈ ps.map Prod.snd, r ≤ b) :
    ∃ qs : Table, (ps.map Prod.fst).Perm (w :: qs.map Prod.fst) ∧
      (ps.map Prod.snd).Perm (r :: qs.map Prod.snd) ∧
      capacity ps = 2^r + capacity qs ∧
      w*(D-r) + price D qs ≤ price D ps := by
  obtain ⟨⟨a,b⟩,hp,e⟩ := List.mem_map.mp hw
  change a = w at e
  subst a
  obtain ⟨ys,hy⟩ := to_front hp
  have hb : r ≤ b := hrmin b (List.mem_map.mpr ⟨_,hp,rfl⟩)
  by_cases e : b = r
  · subst b
    exact ⟨ys, hy.map _, hy.map _, capacity_perm hy, le_of_eq (price_perm D hy).symm⟩
  have hr' : r ∈ ys.map Prod.snd :=
    (List.mem_cons.mp ((hy.map Prod.snd).mem_iff.mp hr)).resolve_left (Ne.symm e)
  obtain ⟨⟨u,v⟩,hp',e'⟩ := List.mem_map.mp hr'
  change v = r at e'
  subst v
  obtain ⟨zs,hz⟩ := to_front hp'
  have h := hy.trans (hz.cons _)
  have hu : w ≤ u := hwmin u ((h.map Prod.fst).mem_iff.mpr (by simp))
  refine ⟨(u,b)::zs, h.map _, (h.map Prod.snd).trans (List.Perm.swap _ _ _), ?_, ?_⟩
  · rw [capacity_perm h, capacity_cons, capacity_cons, capacity_cons]
    simp [add_left_comm]
  · rw [price_perm D h, price_cons, price_cons, price_cons]
    dsimp only
    have hh : D-b ≤ D-r := Nat.sub_le_sub_left hb _
    have hc := Nat.mul_le_mul_left (u-w) hh
    rw [Nat.sub_mul, Nat.sub_mul] at hc
    have hp := Nat.mul_le_mul_right (D-b) hu
    have hq := Nat.mul_le_mul_right (D-r) hu
    omega

private theorem cap_dvd {r : ℕ} {ps : Table} (h : ∀ a ∈ ps.map Prod.snd, r ≤ a) :
    2^r ∣ capacity ps := by
  induction ps with
  | nil => exact dvd_zero _
  | cons p ps ih =>
    rw [capacity_cons]
    exact Nat.dvd_add (Nat.pow_dvd_pow _ (h _ List.mem_cons_self))
      (ih fun _ ha => h _ (List.mem_cons_of_mem _ ha))

/-- The deepest position occurs at least twice. After removing the first,
if all other residual heights exceeded r, then 2^(r+1) would divide 2^r. -/
theorem another {D r : ℕ} {ps : Table}
    (hcap : 2^r + capacity ps = 2^D) (hn : ps ≠ [])
    (hr : ∀ a ∈ ps.map Prod.snd, r ≤ a) : r < D ∧ r ∈ ps.map Prod.snd := by
  have hp : 0 < capacity ps := by
    cases ps with
    | nil => contradiction
    | cons p ps => rw [capacity_cons]; exact Nat.add_pos_left (by positivity) _
  have hlt : r < D := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  refine ⟨hlt, ?_⟩
  by_contra h
  have hd : 2^(r+1) ∣ capacity ps := cap_dvd (fun a ha =>
    lt_of_le_of_ne (hr a ha) (fun e => h (e.symm ▸ ha)))
  have ha := Nat.dvd_sub (Nat.pow_dvd_pow 2 hlt) hd
  rw [← hcap, Nat.add_sub_cancel] at ha
  have he := Nat.le_of_dvd (by positivity) ha
  exact (not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r))) he

/-- Contract the two minimum weights. The original code costs at least
the contracted code plus the weight of the new node. -/
theorem contract {D x y : ℕ} {ws : List ℕ} {ps : Table}
    (hcap : capacity ps = 2^D) (hw : (ps.map Prod.fst).Perm (x :: y :: ws))
    (hx : ∀ a ∈ y :: ws, x ≤ a) (hy : ∀ a ∈ ws, y ≤ a) :
    ∃ qs : Table, capacity qs = 2^D ∧
      (qs.map Prod.fst).Perm ((x+y) :: ws) ∧ price D qs + x + y ≤ price D ps := by
  have hn : ∃ r, r ∈ ps.map Prod.snd := by
    obtain ⟨p,hp,_⟩ := List.mem_map.mp (hw.mem_iff.mpr List.mem_cons_self)
    exact ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩⟩
  let r := Nat.find hn
  have hr : r ∈ ps.map Prod.snd := Nat.find_spec hn
  have hm : ∀ a ∈ ps.map Prod.snd, r ≤ a := fun _ h => Nat.find_min' hn h
  have hm₁ : ∀ a ∈ ps.map Prod.fst, x ≤ a := by
    intro a ha
    rcases List.mem_cons.mp (hw.mem_iff.mp ha) with rfl | ha'
    · exact le_rfl
    · exact hx _ ha'
  obtain ⟨ps₁,hw₁,hr₁,hc₁,hp₁⟩ := place D x r ps (hw.mem_iff.mpr List.mem_cons_self) hr hm₁ hm
  have hyw := (hw₁.symm.trans hw).cons_inv
  have hne : ps₁ ≠ [] := by
    have := hyw.length_eq
    intro h
    simp [h] at this
  have hm' : ∀ a ∈ ps₁.map Prod.snd, r ≤ a :=
    fun a ha => hm a (hr₁.mem_iff.mpr (List.mem_cons_of_mem _ ha))
  obtain ⟨hD,hr'⟩ := another (hc₁.symm.trans hcap) hne hm'
  have hm₂ : ∀ a ∈ ps₁.map Prod.fst, y ≤ a := by
    intro a ha
    rcases List.mem_cons.mp (hyw.mem_iff.mp ha) with rfl | ha'
    · exact le_rfl
    · exact hy _ ha'
  obtain ⟨ps₂,hw₂,_,hc₂,hp₂⟩ := place D y r ps₁ (hyw.mem_iff.mpr List.mem_cons_self) hr' hm₂ hm'
  refine ⟨(x+y,r+1) :: ps₂, ?_, ((hw₂.symm.trans hyw).cons_inv).cons _, ?_⟩
  · rw [capacity_cons, ← hcap, hc₁, hc₂]
    dsimp only
    rw [pow_succ]
    omega
  · rw [price_cons]
    dsimp only
    have hx' : x*(D-r) = x*(D-(r+1)) + x := by
      rw [← Nat.mul_succ, show (D-(r+1)).succ = D-r by omega]
    have hy' : y*(D-r) = y*(D-(r+1)) + y := by
      rw [← Nat.mul_succ, show (D-(r+1)).succ = D-r by omega]
    rw [add_mul]
    omega

end Plan
open Plan

/-- All roots have accurate cached weights. Internal caches need not be
inspected once a tree has become an element of the forest. -/
def validF (ts : List (Tree α)) : Prop := ∀ t ∈ ts, cachedWeight t = weight t

/-- Huffman's output costs no more than the existing forest plus the
price of any compatible table of residual heights satisfying Kraft. -/
theorem greedy_bound [Inhabited α] (ts : List (Tree α))
    (hn : ts ≠ []) (hs : sortedByWeight ts) (hv : validF ts)
    (D : ℕ) (ps : Table) (hc : capacity ps = 2^D)
    (hw : (ps.map Prod.fst).Perm (ts.map cachedWeight)) :
    cost (huffman ts) ≤ (ts.map cost).sum + price D ps := by
  match ts with
  | [] => contradiction
  | [t] => simp [huffman]
  | l :: r :: ts =>
    have hl := hv l List.mem_cons_self
    have hr := hv r (by simp)
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hs
    obtain ⟨h₃,h₄⟩ := List.pairwise_cons.mp h₂
    have hm₁ : ∀ a ∈ (r :: ts).map cachedWeight, cachedWeight l ≤ a := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      exact h₁ t ht
    have hm₂ : ∀ a ∈ ts.map cachedWeight, cachedWeight r ≤ a := by
      intro a ha
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
      exact h₃ t ht
    obtain ⟨qs,hcap,hweights,hprice⟩ :=
      contract (x := cachedWeight l) (y := cachedWeight r) (ws := ts.map cachedWeight)
        hc hw hm₁ hm₂
    let u := uniteTrees l r
    have hp := insortTree_perm u ts
    have hn' : insortTree u ts ≠ [] :=
      List.length_pos_iff.mp (by rw [hp.length_eq]; simp)
    have hv' : validF (insortTree u ts) := by
      intro v h
      rcases List.mem_cons.mp (hp.mem_iff.mp h) with e|h'
      · rw [e]
        exact congrArg₂ (· + ·) hl hr
      · exact hv v (by simp [h'])
    have hw' : (qs.map Prod.fst).Perm ((insortTree u ts).map cachedWeight) :=
      hweights.trans (hp.map cachedWeight).symm
    rw [huffman]
    refine (greedy_bound _ hn' (insortTree_sorted _ h₄) hv' D qs hcap hw').trans ?_
    rw [(hp.map cost).sum_eq]
    simp only [u, uniteTrees, List.map_cons, List.sum_cons, cost]
    omega
termination_by ts.length
decreasing_by exact insort_shorter _ _ _

private theorem initial_forest {ts : List (Tree α)} (hh : heightF ts = 0) :
    validF ts ∧ (ts.map cost).sum = 0 ∧
      (forestLeaves ts).map Prod.snd = ts.map cachedWeight := by
  induction ts with
  | nil => simp [validF, forestLeaves]
  | cons t ts ih =>
    rw [heightF] at hh
    obtain ⟨hv,hc,hw⟩ := ih (by omega)
    have ht : height t = 0 := by omega
    cases t with
    | node => simp [height] at ht
    | leaf w a =>
      refine ⟨?_, by simp [cost,hc], ?_⟩
      · intro t h
        rcases List.mem_cons.mp h with rfl|h'
        · rfl
        · exact hv _ h'
      · simp [forestLeaves, leaves, cachedWeight] at hw ⊢
        exact hw

/-- Theorem 13.7. Every consistent comparison tree with identical alphabet
and frequencies costs at least as much as the constructed tree. -/
theorem huffman_optimum [DecidableEq α] [Inhabited α] {ts : List (Tree α)}
    (hcons : consistentF ts) (hh : heightF ts = 0)
    (hs : sortedByWeight ts) (hn : ts ≠ []) : optimum (huffman ts) := by
  intro u hu ha hf
  obtain ⟨hv,hc,hw⟩ := initial_forest hh
  have hperm := (comparable_leaves (huffman_consistent hcons hn) hu ha hf).symm.trans
    (huffman_leaves ts hn)
  have he : ((table (height u) u).map Prod.fst).Perm (ts.map cachedWeight) := by
    rw [table_weights, ← hw]
    exact hperm.map Prod.snd
  have h := greedy_bound ts hn hs hv _ _ (kraft u le_rfl) he
  have hp := table_price u le_rfl 0
  simp only [add_zero, mul_zero] at hp
  rwa [hc, zero_add, hp] at h

end FunctionalAlgorithms.Huffman

namespace FunctionalAlgorithms.Huffman
open Tree
variable {α : Type*} [DecidableEq α]

/-! ## 13.5–13.6. Structural transformations -/

theorem freq_absent {t : Tree α} {a : α} (ha : a ∉ alphabet t) : freq t a = 0 := by
  induction t with
  | leaf w b =>
    rw [freq_leaf, if_neg]
    simpa [alphabet, leaves] using ha
  | node w l r hl hr =>
    rw [alphabet_node, Set.mem_union, not_or] at ha
    rw [freq_node, hl ha.1, hr ha.2, zero_add]

theorem freq_children {w : ℕ} {l r : Tree α} (ht : consistent (node w l r)) (a : α) :
    (a ∈ alphabet l → freq (node w l r) a = freq l a) ∧
    (a ∈ alphabet r → freq (node w l r) a = freq r a) := by
  have hd := ((consistent_node ..).mp ht).1
  constructor
  · intro h
    rw [freq_node,freq_absent (hd _ h),add_zero]
  · intro h
    rw [freq_node,freq_absent (show a ∉ alphabet l from fun he => hd _ he h),zero_add]

def splitLeaf (t : Tree α) (wa : ℕ) (a : α) (wb : ℕ) (b : α) : Tree α :=
  match t with
  | leaf w c => if c = a then node w (leaf wa a) (leaf wb b) else leaf w c
  | node w l r => node w (splitLeaf l wa a wb b) (splitLeaf r wa a wb b)

theorem split_absent {t : Tree α} {a : α} (wa wb : ℕ) (b : α) (ha : a ∉ alphabet t) :
    splitLeaf t wa a wb b = t := by
  induction t with
  | leaf w c =>
    have h : a ≠ c := by simpa [alphabet, leaves] using ha
    simp [splitLeaf, h.symm]
  | node w l r hl hr =>
    rw [alphabet_node, Set.mem_union, not_or] at ha
    rw [splitLeaf, hl ha.1, hr ha.2]

theorem split_cost_weight {t : Tree α} {a : α} {wa wb : ℕ} (b : α)
    (ht : consistent t) (ha : a ∈ alphabet t) (hw : freq t a = wa + wb) :
    weight (splitLeaf t wa a wb b) = weight t ∧
    cost (splitLeaf t wa a wb b) = cost t + wa + wb := by
  induction t with
  | leaf w c =>
    have e : a = c := by simpa [alphabet, leaves] using ha
    subst c
    simp [freq_leaf] at hw
    simp [splitLeaf, cost, weight, hw]
  | node w l r hl hr =>
    obtain ⟨hd,h₁,h₂⟩ := (consistent_node ..).mp ht
    rw [alphabet_node, Set.mem_union] at ha
    rw [splitLeaf, weight, cost, cost, weight]
    rcases ha with h|h
    · obtain ⟨he,hc⟩ := hl h₁ h (((freq_children ht a).1 h).symm.trans hw)
      rw [split_absent wa wb b (hd a h), he, hc]
      omega
    · obtain ⟨he,hc⟩ := hr h₂ h (((freq_children ht a).2 h).symm.trans hw)
      rw [split_absent wa wb b (show a ∉ alphabet l from fun hx => hd a hx h), he, hc]
      omega

/-- Lemma 13.3. -/
theorem split_cost {t : Tree α} {a : α} {wa wb : ℕ} (b : α)
    (ht : consistent t) (ha : a ∈ alphabet t) (hw : freq t a = wa + wb) :
    cost (splitLeaf t wa a wb b) = cost t + wa + wb :=
  (split_cost_weight b ht ha hw).2

def splitLeafF (ts : List (Tree α)) (wa : ℕ) (a : α) (wb : ℕ) (b : α) :=
  ts.map (fun t => splitLeaf t wa a wb b)

theorem split_cached (t : Tree α) (wa : ℕ) (a : α) (wb : ℕ) (b : α) :
    cachedWeight (splitLeaf t wa a wb b) = cachedWeight t := by
  cases t with
  | leaf w c => rw [splitLeaf]; split <;> rfl
  | node => rfl

theorem split_insort (t : Tree α) (ts : List (Tree α)) (wa : ℕ) (a : α) (wb : ℕ) (b : α) :
    splitLeafF (insortTree t ts) wa a wb b =
      insortTree (splitLeaf t wa a wb b) (splitLeafF ts wa a wb b) := by
  apply List.map_orderedInsert byWeight byWeight (fun t => splitLeaf t wa a wb b)
  all_goals intros; simp only [byWeight, split_cached]

/-- Lemma 13.6. For a nonempty forest the commutation is unconditional:
the split copies the old cached weight, so insertion makes the same decisions. -/
theorem split_huffman [Inhabited α] (ts : List (Tree α)) (wa : ℕ) (a : α) (wb : ℕ) (b : α)
    (h : ts ≠ []) : splitLeaf (huffman ts) wa a wb b = huffman (splitLeafF ts wa a wb b) := by
  match ts with
  | [] => contradiction
  | [t] => simp [huffman, splitLeafF]
  | l :: r :: ts =>
    have hn : insortTree (uniteTrees l r) ts ≠ [] :=
      List.length_pos_iff.mp (by rw [(insortTree_perm _ _).length_eq]; simp)
    rw [huffman, split_huffman _ _ _ _ _ hn, split_insort]
    simp only [splitLeafF, List.map_cons]
    conv => rhs; rw [huffman]
    simp only [uniteTrees, splitLeaf, split_cached]
termination_by ts.length
decreasing_by exact insort_shorter _ _ _

/-- Return a if a is absent or does not have a sibling leaf. -/
def sibling (t : Tree α) (a : α) : α :=
  match t with
  | leaf _ _ => a
  | node _ (leaf _ b) (leaf _ c) => if a = b then c else if a = c then b else a
  | node _ l r => if inTree a l then sibling l a else sibling r a

def mergeSibling (t : Tree α) (a : α) : Tree α :=
  match t with
  | leaf w b => leaf w b
  | node w (leaf u b) (leaf v c) =>
    if a = b ∨ a = c then leaf (u+v) a else node w (leaf u b) (leaf v c)
  | node w l r => node w (mergeSibling l a) (mergeSibling r a)

theorem merge_absent {t : Tree α} {a : α} (h : a ∉ alphabet t) :
    sibling t a = a ∧ mergeSibling t a = t := by
  induction t with
  | leaf => exact ⟨rfl,rfl⟩
  | node w l r hl hr =>
    rw [alphabet_node,Set.mem_union,not_or] at h
    specialize hl h.1
    specialize hr h.2
    cases l <;> cases r <;>
      simp only [sibling,mergeSibling,hl.1,hr.1,ite_self,hl.2,hr.2,and_true]
    simp [alphabet, leaves] at h
    simp [h.1,h.2]

theorem sibling_info {t : Tree α} {a : α} (ht : consistent t) (hn : sibling t a ≠ a) :
    a ∈ alphabet t ∧ sibling t a ∈ alphabet t ∧
    weight (mergeSibling t a) = weight t ∧
    cost (mergeSibling t a) + freq t a + freq t (sibling t a) = cost t := by
  induction t with
  | leaf => exact (hn rfl).elim
  | node w l r hl hr =>
    obtain ⟨hd,h₁,h₂⟩ := (consistent_node ..).mp ht
    have aux (hs : sibling (node w l r) a =
        if inTree a l then sibling l a else sibling r a)
        (hm : mergeSibling (node w l r) a = node w (mergeSibling l a) (mergeSibling r a)) :
        a ∈ alphabet (node w l r) ∧ sibling (node w l r) a ∈ alphabet (node w l r) ∧
        weight (mergeSibling (node w l r) a) = weight (node w l r) ∧
        cost (mergeSibling (node w l r) a) + freq (node w l r) a +
          freq (node w l r) (sibling (node w l r) a) = cost (node w l r) := by
      rw [hs] at hn ⊢
      rw [hm, alphabet_node, weight, weight, cost, cost]
      by_cases hal : a ∈ alphabet l
      · rw [if_pos ((inTree_iff ..).mpr hal)] at hn ⊢
        obtain ⟨_,hsib,hw,hc⟩ := hl h₁ hn
        rw [(merge_absent (hd a hal)).2, hw, (freq_children ht _).1 hal, (freq_children ht _).1 hsib]
        refine ⟨Or.inl hal,Or.inl hsib,rfl,?_⟩
        omega
      · rw [if_neg (mt (inTree_iff ..).mp hal)] at hn ⊢
        obtain ⟨ha,hsib,hw,hc⟩ := hr h₂ hn
        rw [(merge_absent hal).2, hw, (freq_children ht _).2 ha, (freq_children ht _).2 hsib]
        refine ⟨Or.inr ha,Or.inr hsib,rfl,?_⟩
        omega
    cases l with
    | node => exact aux rfl rfl
    | leaf u b =>
      cases r with
      | node => exact aux rfl rfl
      | leaf v c =>
        have hbc : b ≠ c := by simpa [alphabet,leaves] using hd
        rw [sibling] at hn
        by_cases hab : a = b
        · subst a
          simp [sibling, mergeSibling, alphabet, leaves, weight, cost, freq_node,
            freq_leaf,hbc,hbc.symm]
        by_cases hac : a = c
        · subst a
          simp [sibling, mergeSibling, alphabet, leaves, weight, cost, freq_node,
            freq_leaf,hbc,hbc.symm,add_comm]
        simp [hab,hac] at hn

/-- Lemma 13.2. -/
theorem merge_sibling_cost {t : Tree α} {a : α} (ht : consistent t) (hn : sibling t a ≠ a) :
    cost (mergeSibling t a) + freq t a + freq t (sibling t a) = cost t :=
  (sibling_info ht hn).2.2.2

open Plan

private def firstSymbol : Tree α → α
  | leaf _ a => a
  | node _ l _ => firstSymbol l

/-- An optimum tree beats every admissible table of the same weights.
Run Huffman on its leaves and apply the stronger greedy bound. -/
theorem optimum_le_table {t : Tree α} (ht : consistent t) (ho : optimum t)
    {D : ℕ} {ps : Table} (hc : capacity ps = 2^D)
    (hw : (ps.map Prod.fst).Perm ((leaves t).map Prod.snd)) :
    cost t ≤ price D ps := by
  letI : Inhabited α := ⟨firstSymbol t⟩
  let ts := (leaves t).map (fun p => leaf p.2 p.1)
  let fs := ts.insertionSort byWeight
  have hp : fs.Perm ts := List.perm_insertionSort _ _
  have hn : fs ≠ [] := by
    have hh : ∀ s : Tree α, leaves s ≠ [] := by
      intro s
      induction s <;> simp [leaves, *]
    rw [← List.length_pos_iff,hp.length_eq]
    simpa [ts] using List.length_pos_iff.mpr (hh t)
  have hv : validF fs := by
    intro v h
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp (show v ∈ ts from hp.mem_iff.mp h)
    rfl
  have hs : sortedByWeight fs := List.sorted_insertionSort _ _
  have hg : (forestLeaves fs).Perm (forestLeaves ts) := hp.flatMap (fun _ _ => .refl _)
  have he : forestLeaves ts = leaves t := by
    unfold ts forestLeaves
    generalize leaves t = xs
    induction xs with
    | nil => rfl
    | cons p xs ih => simp [leaves,ih]
  rw [he] at hg
  have hu := (huffman_leaves fs hn).trans hg
  have hu' := ho (huffman fs) ((hu.map Prod.fst).nodup_iff.mpr ht)
    (Set.ext fun _ => (hu.map Prod.fst).symm.mem_iff)
    (funext fun a => ((hu.symm.map (fun p : α × ℕ => if p.1 = a then p.2 else 0))).sum_eq)
  have hm : ts.map cachedWeight = (leaves t).map Prod.snd := by
    simp [ts,Function.comp_def,cachedWeight]
  have hc' : (fs.map cost).sum = 0 := by
    rw [(hp.map cost).sum_eq]
    simp [ts,Function.comp_def,cost]
  rw [← hm] at hw
  have h := greedy_bound fs hn hs hv D ps hc (hw.trans (hp.map cachedWeight).symm)
  rw [hc',zero_add] at h
  exact hu'.trans h

private theorem split_lists {t : Tree α} {a : α} {wa wb : ℕ} (b : α)
    (ht : consistent t) (ha : a ∈ alphabet t) (hw : freq t a = wa + wb) :
    ∃ ps, (leaves t).Perm ((a,wa+wb)::ps) ∧
      (leaves (splitLeaf t wa a wb b)).Perm ((a,wa)::(b,wb)::ps) := by
  induction t with
  | leaf w c =>
    have e : a = c := by simpa [alphabet, leaves] using ha
    subst c
    simp [freq_leaf] at hw
    subst w
    exact ⟨[], .refl _, by simp [splitLeaf,leaves]⟩
  | node w l r hl hr =>
    obtain ⟨hd,h₁,h₂⟩ := (consistent_node ..).mp ht
    rw [alphabet_node,Set.mem_union] at ha
    rw [splitLeaf,leaves,leaves]
    rcases ha with h|h
    · obtain ⟨ps,hl₁,hl₂⟩ := hl h₁ h (((freq_children ht a).1 h).symm.trans hw)
      rw [split_absent wa wb b (hd a h)]
      exact ⟨ps ++ leaves r,hl₁.append_right _,hl₂.append_right _⟩
    · obtain ⟨ps,hr₁,hr₂⟩ := hr h₂ h (((freq_children ht a).2 h).symm.trans hw)
      rw [split_absent wa wb b (show a ∉ alphabet l from fun hx => hd a hx h)]
      exact ⟨ps ++ leaves l,List.perm_append_comm.trans (hr₁.append_right _),
        List.perm_append_comm.trans (hr₂.append_right _)⟩

private theorem contract_unordered {D x y : ℕ} {ws : List ℕ} {ps : Table}
    (hc : capacity ps = 2^D) (hw : (ps.map Prod.fst).Perm (x :: y :: ws))
    (hm : ∀ a ∈ ws, x ≤ a ∧ y ≤ a) :
    ∃ qs : Table, capacity qs = 2^D ∧
      (qs.map Prod.fst).Perm ((x+y) :: ws) ∧ price D qs + x + y ≤ price D ps := by
  rcases le_total x y with h|h
  · exact contract hc hw (List.forall_mem_cons.mpr ⟨h,fun a ha => (hm a ha).1⟩)
      (fun a ha => (hm a ha).2)
  · obtain ⟨qs,hq,hp,he⟩ := contract hc (hw.trans (List.Perm.swap _ _ _))
      (List.forall_mem_cons.mpr ⟨h,fun a ha => (hm a ha).2⟩) (fun a ha => (hm a ha).1)
    rw [add_comm y x] at hp
    exact ⟨qs,hq,hp,by omega⟩

/-- Lemma 13.5. Split a leaf of an optimal tree into the two least weights. -/
theorem split_optimum {t : Tree α} {a b : α} {wa wb : ℕ}
    (ht : consistent t) (ho : optimum t) (ha : a ∈ alphabet t) (hb : b ∉ alphabet t)
    (hw : freq t a = wa + wb) (hm : ∀ c ∈ alphabet t, wa ≤ freq t c ∧ wb ≤ freq t c) :
    optimum (splitLeaf t wa a wb b) := by
  intro u hu hA hF
  obtain ⟨ps,hp,hq⟩ := split_lists b ht ha hw
  have hd := (hp.map Prod.fst).nodup_iff.mp ht
  simp only [List.map_cons, List.nodup_cons] at hd
  have hb' : b ∉ ps.map Prod.fst := fun h =>
    hb ((hp.map Prod.fst).mem_iff.mpr (List.mem_cons_of_mem _ h))
  have hs : consistent (splitLeaf t wa a wb b) := by
    apply (hq.map Prod.fst).nodup_iff.mpr
    simp [hd.1,hb',hd.2,show a ≠ b from fun e => hb (e ▸ ha)]
  have he := (comparable_leaves hs hu hA hF).symm.trans hq
  have hpw : ((table (height u) u).map Prod.fst).Perm (wa :: wb :: ps.map Prod.snd) := by
    rw [table_weights]; exact he.map Prod.snd
  have hm' : ∀ v ∈ ps.map Prod.snd, wa ≤ v ∧ wb ≤ v := by
    intro v hv
    obtain ⟨⟨c,w⟩,hc,e⟩ := List.mem_map.mp hv
    change w = v at e
    subst v
    have hh : (c,w) ∈ leaves t := hp.mem_iff.mpr (List.mem_cons_of_mem _ hc)
    have hc' : c ∈ alphabet t := List.mem_map.mpr ⟨_,hh,rfl⟩
    have hfreq : freq t c = w := frequency_mem ht hh
    rw [← hfreq]
    exact hm c hc'
  obtain ⟨qs,hc,hw',hcost⟩ := contract_unordered (kraft u le_rfl) hpw hm'
  have hle := optimum_le_table ht ho hc (hw'.trans (hp.map Prod.snd).symm)
  have heq := table_price u le_rfl 0
  simp only [add_zero,mul_zero] at heq
  rw [split_cost b ht ha hw]
  omega

end FunctionalAlgorithms.Huffman

namespace FunctionalAlgorithms.Huffman
open Tree
variable {α : Type*} [DecidableEq α]

/-! ## 13.1. Codes from full binary trees -/

/-- False and true are respectively the left and right edge labels. -/
def codeword : Tree α → α → List Bool
  | leaf _ _, _ => []
  | node _ l r, a =>
    if inTree a l then false :: codeword l a
    else if inTree a r then true :: codeword r a else []

def readOne : Tree α → List Bool → Option (α × List Bool)
  | leaf _ a, bs => some (a,bs)
  | node _ _ _, [] => none
  | node _ l _, false :: bs => readOne l bs
  | node _ _ r, true :: bs => readOne r bs

theorem codeword_length (t : Tree α) (a : α) : (codeword t a).length = depth t a := by
  induction t with
  | leaf => rfl
  | node w l r hl hr =>
    rw [codeword,depth]
    split_ifs <;> simp [hl,hr]

theorem read_codeword {a : α} {t : Tree α} (ha : a ∈ alphabet t) (suffix : List Bool) :
    readOne t (codeword t a ++ suffix) = some (a,suffix) := by
  induction t with
  | leaf w b =>
    have : a = b := by simpa [alphabet,leaves] using ha
    subst b
    rfl
  | node w l r hl hr =>
    rw [alphabet_node,Set.mem_union] at ha
    by_cases h : a ∈ alphabet l
    · rw [codeword, if_pos ((inTree_iff ..).mpr h), List.cons_append, readOne]
      exact hl h
    · have h' := ha.resolve_left h
      rw [codeword, if_neg (mt (inTree_iff ..).mp h), if_pos ((inTree_iff ..).mpr h'),
        List.cons_append, readOne]
      exact hr h'

theorem prefix_free {a b : α} {t : Tree α} (ha : a ∈ alphabet t) (hb : b ∈ alphabet t)
    {suffix : List Bool} (h : codeword t a ++ suffix = codeword t b) : a = b ∧ suffix = [] := by
  have he := read_codeword ha suffix
  have hf := read_codeword hb []
  rw [List.append_nil] at hf
  rw [h,hf] at he
  exact Prod.mk.inj (Option.some.inj he).symm

def encode (t : Tree α) (xs : List α) := xs.flatMap (codeword t)

/-- The two code trees on pp. 151–152. -/
def code₁ : Tree Char :=
  uniteTrees (leaf 4 'a') (uniteTrees (leaf 2 'b') (uniteTrees (leaf 1 'c') (leaf 1 'd')))

def code₂ : Tree Char :=
  uniteTrees (uniteTrees (leaf 4 'a') (leaf 2 'b')) (uniteTrees (leaf 1 'c') (leaf 1 'd'))

theorem code_example :
    encode code₁ "abacabad".toList =
      [false,true,false,false,true,true,false,false,true,false,false,true,true,true] ∧
    (encode code₂ "abacabad".toList).length = 16 ∧ cost code₁ = 14 ∧ cost code₂ = 16 := by
  decide

end FunctionalAlgorithms.Huffman
