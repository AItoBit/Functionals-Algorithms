import Huffman
import Mathlib.Tactic.Linarith

/-!
# Huffman coding — Symbol exchanges

Chapter 13, §§13.5–13.6. A permutation moves a symbol together with its
weight. The cost uses the recursively computed weight of each subtree,
as in the definition on p. 157. Cached internal weights play no role.
-/

namespace FunctionalAlgorithms.Huffman

open Tree
variable {α : Type*} [DecidableEq α] {t : Tree α} {a b c d : α}

def relabel (W : α → ℕ) (σ : Equiv.Perm α) : Tree α → Tree α
  | leaf _ x => leaf (W (σ x)) (σ x)
  | node w l r => node w (relabel W σ l) (relabel W σ r)

def swapSyms (t : Tree α) (a b : α) := relabel (freq t) (Equiv.swap a b) t

omit [DecidableEq α] in
theorem relabel_leaves (W : α → ℕ) (σ : Equiv.Perm α) (t : Tree α) :
    leaves (relabel W σ t) = (leaves t).map (fun p => (σ p.1, W (σ p.1))) := by
  induction t <;> simp [relabel, leaves, *]

omit [DecidableEq α] in
theorem relabel_labels (W : α → ℕ) (σ : Equiv.Perm α) (t : Tree α) :
    (leaves (relabel W σ t)).map Prod.fst = ((leaves t).map Prod.fst).map σ := by
  simp [relabel_leaves, Function.comp_def]

omit [DecidableEq α] in
theorem relabel_mem (W : α → ℕ) (σ : Equiv.Perm α) (t : Tree α) (x : α) :
    σ x ∈ alphabet (relabel W σ t) ↔ x ∈ alphabet t := by
  simp only [alphabet, Set.mem_setOf, relabel_labels, List.mem_map, σ.injective.eq_iff]
  simp

omit [DecidableEq α] in
theorem relabel_consistent (W : α → ℕ) (σ : Equiv.Perm α) (ht : consistent t) :
    consistent (relabel W σ t) := by
  rw [consistent, relabel_labels]
  exact List.Nodup.map σ.injective ht

theorem relabel_freq (W : α → ℕ) (σ : Equiv.Perm α) (ht : consistent t)
    (hx : a ∈ alphabet t) : freq (relabel W σ t) (σ a) = W (σ a) := by
  obtain ⟨⟨b,v⟩,hm,e⟩ := List.mem_map.mp hx
  change b = a at e
  subst b
  apply frequency_mem (relabel_consistent W σ ht)
  rw [relabel_leaves]
  exact List.mem_map.mpr ⟨_, hm, rfl⟩

theorem relabel_depth (W : α → ℕ) (σ : Equiv.Perm α) (t : Tree α) (a : α) :
    depth (relabel W σ t) (σ a) = depth t a := by
  have hm (u : Tree α) : inTree (σ a) (relabel W σ u) = inTree a u := by
    exact Bool.eq_iff_iff.mpr (by rw [inTree_iff, inTree_iff, relabel_mem])
  induction t <;> simp [relabel, depth, *]

theorem depth_max (t : Tree α) (a : α) : depth t a ≤ height t := by
  induction t with
  | leaf => exact le_rfl
  | node w l r il ir => rw [height, depth]; split_ifs <;> omega

def occurs (t : Tree α) (x : α) : ℕ := if inTree x t then 1 else 0

theorem depth_absent {x : α} (h : x ∉ alphabet t) : depth t x = 0 := by
  cases t with
  | leaf => rfl
  | node w l r =>
    rw [alphabet_node, Set.mem_union, not_or] at h
    simp [depth, inTree_iff, h]

theorem depth_children {w : ℕ} {l r : Tree α} (ht : consistent (node w l r)) (x : α) :
    occurs (node w l r) x = occurs l x + occurs r x ∧
    depth (node w l r) x = depth l x + depth r x + occurs (node w l r) x := by
  have hd := ((consistent_node ..).mp ht).1
  by_cases hl : x ∈ alphabet l
  · have hr := hd x hl
    simp [occurs, depth, inTree_iff, alphabet_node, hl, hr, depth_absent hr]
  · by_cases hr : x ∈ alphabet r
    · simp [occurs, depth, inTree_iff, alphabet_node, hl, hr, depth_absent hl]
    · simp [occurs, depth, inTree_iff, alphabet_node, hl, hr, depth_absent hl, depth_absent hr]

/-- At each depth, only the two exchanged symbols can change the total.
The occurrence indicators let the induction handle absent symbols too. -/
theorem relabel_account (t : Tree α) (a b : α) (W : α → ℕ) (ht : consistent t)
    (hW : ∀ p ∈ leaves t, W p.1 = p.2) :
    let u := relabel W (Equiv.swap a b) t
    weight u + W a * occurs t a + W b * occurs t b =
      weight t + W b * occurs t a + W a * occurs t b ∧
    cost u + W a * depth t a + W b * depth t b =
      cost t + W b * depth t a + W a * depth t b := by
  induction t with
  | leaf w x =>
    have e : W x = w := hW (x,w) (by simp [leaves])
    subst w
    by_cases ha : x = a
    · subst x
      by_cases hb : a = b
      · subst b; simp [relabel, weight, cost, depth, occurs, inTree_iff, alphabet, leaves]
      · simp [relabel, weight, cost, depth, occurs, inTree_iff, alphabet, leaves, Ne.symm hb, add_comm]
    · by_cases hb : x = b
      · subst x
        simp [relabel, weight, cost, depth, occurs, inTree_iff, alphabet, leaves, Ne.symm ha, add_comm]
      · simp [relabel, weight, cost, depth, occurs, inTree_iff, alphabet, leaves, Ne.symm ha,
          Ne.symm hb, Equiv.swap_apply_of_ne_of_ne ha hb]
  | node w l r il ir =>
    obtain ⟨_, hl, hr⟩ := (consistent_node ..).mp ht
    obtain ⟨iw, ic⟩ := il hl (fun p hp => hW p (by rw [leaves]; exact List.mem_append_left _ hp))
    obtain ⟨jw, jc⟩ := ir hr (fun p hp => hW p (by rw [leaves]; exact List.mem_append_right _ hp))
    obtain ⟨oa, da⟩ := depth_children ht a
    obtain ⟨ob, db⟩ := depth_children ht b
    dsimp only [relabel, weight, cost]
    rw [da, db, oa, ob]
    constructor <;> linarith

theorem swap_cost_eq (ht : consistent t) (a b : α) :
    cost (swapSyms t a b) + freq t a * depth t a + freq t b * depth t b =
      cost t + freq t b * depth t a + freq t a * depth t b := by
  apply (relabel_account t a b (freq t) ht ?_).2
  rintro ⟨x, w⟩ hp
  exact frequency_mem ht hp

/-- Lemma 13.1. -/
theorem swap_cost (ht : consistent t) (_ha : a ∈ alphabet t) (_hb : b ∈ alphabet t)
    (hw : freq t a ≤ freq t b) (hd : depth t a ≤ depth t b) :
    cost (swapSyms t a b) ≤ cost t := by
  have hp := Nat.mul_le_mul_right (depth t b - depth t a) hw
  nlinarith [swap_cost_eq ht a b, Nat.sub_add_cancel hd]

/-- The displayed definition on p. 159 places no order between a and b. -/
def minima (t : Tree α) (a b : α) : Prop :=
  a ∈ alphabet t ∧ b ∈ alphabet t ∧ a ≠ b ∧
    ∀ x ∈ alphabet t, x ≠ a → x ≠ b → freq t a ≤ freq t x ∧ freq t b ≤ freq t x

theorem minima.symm (h : minima t a b) : minima t b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, fun x hx hxb hxa => (h.2.2.2 x hx hxa hxb).symm⟩

/-- After moving a to c's position, the occupant of d's former position is
the image of d under the first swap. This is used when b and c differ. -/
def swapTwo (t : Tree α) (a b c d : α) :=
  swapSyms (swapSyms t a c) b (Equiv.swap a c d)

/-- Resolve aliases before moving either symbol to its target leaf. -/
def swapFourSyms (t : Tree α) (a b c d : α) :=
  if c = b then
    if d = a then swapSyms t a b else swapTwo t b a d c
  else swapTwo t a b c d

theorem swapTwo_cost (ht : consistent t) (h : minima t a b)
    (hc : c ∈ alphabet t) (hd : d ∈ alphabet t) (hbc : c ≠ b)
    (ec : depth t c = height t) (ed : depth t d = height t) (hne : c ≠ d) :
    cost (swapTwo t a b c d) ≤ cost t := by
  let σ := Equiv.swap a c
  have eb : σ b = b := Equiv.swap_apply_of_ne_of_ne h.2.2.1.symm hbc.symm
  have hac : freq t a ≤ freq t c := by
    by_cases he : c = a
    · exact he.symm ▸ le_rfl
    · exact (h.2.2.2 c hc he hbc).1
  have hbd : freq t b ≤ freq t (σ d) := by
    by_cases he : d = a
    · subst d
      have e : σ a = c := Equiv.swap_apply_left a c
      rw [e]
      exact (h.2.2.2 c hc hne hbc).2
    · have e : σ d = d := Equiv.swap_apply_of_ne_of_ne he hne.symm
      rw [e]
      by_cases he' : d = b
      · rw [he']
      · exact (h.2.2.2 d hd he he').2
  have h₁ := swap_cost ht h.1 hc hac (show depth t a ≤ depth t c by rw [ec]; exact depth_max _ _)
  have h₂ := swap_cost (relabel_consistent (freq t) σ ht)
    ((relabel_mem _ σ _ b).mpr h.2.1) ((relabel_mem _ σ _ d).mpr hd)
    (by rw [relabel_freq _ _ ht h.2.1, relabel_freq _ _ ht hd, eb]; exact hbd)
    (by rw [relabel_depth, relabel_depth, ed]; exact depth_max _ _)
  rw [eb] at h₂
  exact h₂.trans h₁

/-- Lemma 13.4. The fully crossed case has equal initial depths, so it
preserves the weighted path length even if the two frequencies differ. -/
theorem swapFourSyms_cost (ht : consistent t) (h : minima t a b)
    (hc : c ∈ alphabet t) (hd : d ∈ alphabet t)
    (ec : depth t c = height t) (ed : depth t d = height t) (hne : c ≠ d) :
    cost (swapFourSyms t a b c d) ≤ cost t := by
  rw [swapFourSyms]
  split
  · next e =>
    split
    · next f =>
      subst c d
      have he := swap_cost_eq ht a b
      rw [ec, ed] at he
      omega
    · next f => exact swapTwo_cost ht h.symm hd hc f ed ec hne.symm
  · next e => exact swapTwo_cost ht h hc hd e ec ed hne

theorem swap_codeword (t : Tree α) (a b x : α) :
    codeword (swapSyms t a b) (Equiv.swap a b x) = codeword t x := by
  let σ := Equiv.swap a b
  have aux (W : α → ℕ) (u : Tree α) : codeword (relabel W σ u) (σ x) = codeword u x := by
    have hm (v : Tree α) : inTree (σ x) (relabel W σ v) = inTree x v := by
      exact Bool.eq_iff_iff.mpr (by rw [inTree_iff, inTree_iff, relabel_mem])
    induction u <;> simp [relabel, codeword, *]
  exact aux _ _

theorem swapTwo_positions (t : Tree α) (hab : a ≠ b) (hcd : c ≠ d) :
    codeword (swapTwo t a b c d) a = codeword t c ∧
    codeword (swapTwo t a b c d) b = codeword t d := by
  let σ := Equiv.swap a c
  have ha : a ≠ σ d := by
    intro he
    exact hcd (σ.injective ((Equiv.swap_apply_right a c).trans he))
  have h₁ := swap_codeword (swapSyms t a c) b (σ d) a
  rw [Equiv.swap_apply_of_ne_of_ne hab ha] at h₁
  have h₂ := swap_codeword (swapSyms t a c) b (σ d) (σ d)
  rw [Equiv.swap_apply_right] at h₂
  have hc := swap_codeword t a c c
  rw [Equiv.swap_apply_right] at hc
  exact ⟨h₁.trans hc, h₂.trans (swap_codeword t a c d)⟩

/-- Check the actual bit strings, including all overlaps between the two pairs. -/
theorem swapFourSyms_positions (t : Tree α) (hab : a ≠ b) (hcd : c ≠ d) :
    codeword (swapFourSyms t a b c d) a = codeword t c ∧
    codeword (swapFourSyms t a b c d) b = codeword t d := by
  unfold swapFourSyms
  split
  · next e =>
    split
    · next f =>
      subst c d
      have ha := swap_codeword t a b b
      have hb := swap_codeword t a b a
      rw [Equiv.swap_apply_right] at ha
      rw [Equiv.swap_apply_left] at hb
      exact ⟨ha, hb⟩
    · exact (swapTwo_positions t hab.symm hcd.symm).symm
  · exact swapTwo_positions t hab hcd

end FunctionalAlgorithms.Huffman
