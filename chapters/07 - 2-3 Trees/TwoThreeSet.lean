import SetClients
import TwoThreeTrees

/-!
# 2-3 trees as sets

Supplement to §§7.1–7.2. The chapter concentrates on completeness. Here we
also show that the same programs implement finite-set search and updates.
The abstract set is read directly from the inorder list.
-/

namespace FunctionalAlgorithms.TwoThreeTrees

open Tree23 UpI UpD
variable {α : Type*} {l m r t : Tree23 α} {x a b : α}

def keys (t : Tree23 α) : Set α := {x | x ∈ inorder t}

theorem keys_leaf : keys (leaf : Tree23 α) = ∅ := by ext; simp [keys, inorder]

/-! Each repair keeps the inorder positions of all remaining keys. -/

theorem node21_inorder (d : UpD α) (a : α) (r : Tree23 α) :
    inorder (treeD (node21 d a r)) = inorder (treeD d) ++ a :: inorder r := by
  cases d <;> cases r <;> simp [node21, treeD, inorder]

theorem node22_inorder (l : Tree23 α) (a : α) (d : UpD α) :
    inorder (treeD (node22 l a d)) = inorder l ++ a :: inorder (treeD d) := by
  cases d <;> cases l <;> simp [node22, treeD, inorder]

theorem node31_inorder (d : UpD α) (a : α) (m : Tree23 α) (b : α) (r : Tree23 α) :
    inorder (treeD (node31 d a m b r)) =
      inorder (treeD d) ++ a :: (inorder m ++ b :: inorder r) := by
  cases d <;> cases m <;> simp [node31, treeD, inorder]

theorem node32_inorder (l : Tree23 α) (a : α) (d : UpD α) (b : α) (r : Tree23 α) :
    inorder (treeD (node32 l a d b r)) =
      inorder l ++ a :: (inorder (treeD d) ++ b :: inorder r) := by
  cases d <;> cases r <;> simp [node32, treeD, inorder]

theorem node33_inorder (l : Tree23 α) (a : α) (m : Tree23 α) (b : α) (d : UpD α) :
    inorder (treeD (node33 l a m b d)) =
      inorder l ++ a :: (inorder m ++ b :: inorder (treeD d)) := by
  cases d <;> cases m <;> simp [node33, treeD, inorder]

theorem split_min_inorder (u : α) {n : ℕ} (ht : AtHeight t (n + 1)) :
    (split_min u t).1 :: inorder (treeD (split_min u t).2) = inorder t := by
  induction t generalizing n with
  | leaf => simp [AtHeight, height] at ht
  | node2 l a r il ir =>
    obtain ⟨k, e, hl, hr⟩ := ht.parts₂
    cases Nat.succ.inj e
    cases n with
    | zero => rw [hl.zero, hr.zero]; rfl
    | succ n =>
      simp only [split_min, hl.not_leaf, Bool.false_and, Bool.false_eq_true, if_false,
        node21_inorder, inorder]
      rw [← List.cons_append, il hl]
  | node3 l a m b r il im ir =>
    obtain ⟨k, e, hl, hm, hr⟩ := ht.parts₃
    cases Nat.succ.inj e
    cases n with
    | zero => rw [hl.zero, hm.zero, hr.zero]; rfl
    | succ n =>
      simp only [split_min, hl.not_leaf, Bool.false_and, Bool.false_eq_true, if_false,
        node31_inorder, inorder]
      rw [← List.cons_append, il hl]

variable [LinearOrder α] {xs ys zs : List α}

abbrev Strict (xs : List α) : Prop := xs.Pairwise (· < ·)

def Valid (t : Tree23 α) : Prop := complete t ∧ Strict (inorder t)

theorem strict_split (h : Strict (xs ++ a :: ys)) :
    Strict xs ∧ Strict ys ∧ (∀ z ∈ xs, z < a) ∧ (∀ z ∈ ys, a < z) := by
  obtain ⟨hl, hr, hc⟩ := List.pairwise_append.mp h
  obtain ⟨ha, hp⟩ := List.pairwise_cons.mp hr
  exact ⟨hl, hp, fun z hz => hc z hz a (by simp), ha⟩

theorem strict_join (hl : Strict xs) (hr : Strict ys)
    (lo : ∀ z ∈ xs, z < a) (hi : ∀ z ∈ ys, a < z) : Strict (xs ++ a :: ys) := by
  refine List.pairwise_append.mpr ⟨hl, List.pairwise_cons.mpr ⟨hi, hr⟩, ?_⟩
  intro u hu v hv
  rcases List.mem_cons.mp hv with rfl | hv
  · exact lo u hu
  · exact lt_trans (lo u hu) (hi v hv)

theorem search_left (h : Strict (xs ++ a :: ys)) (hx : x < a) :
    x ∈ xs ++ a :: ys ↔ x ∈ xs := by
  have hn : x ∉ ys := fun hx' => lt_asymm hx ((strict_split h).2.2.2 _ hx')
  simp [hn, hx.ne]

theorem search_right (h : Strict (xs ++ a :: ys)) (hx : a < x) :
    x ∈ xs ++ a :: ys ↔ x ∈ ys := by
  have hn : x ∉ xs := fun hx' => lt_asymm hx ((strict_split h).2.2.1 _ hx')
  simp [hn, hx.ne']

theorem isin_iff (x : α) (ht : Strict (inorder t)) : isin t x = true ↔ x ∈ inorder t := by
  induction t with
  | leaf => simp [isin, inorder]
  | node2 l a r il ir =>
    rw [inorder] at ht
    rw [isin, inorder]
    obtain ⟨hl, hr, _, _⟩ := strict_split ht
    split
    · next h => rw [search_left ht h, il hl]
    · next h =>
      split
      · next e => simp [e]
      · next e => rw [search_right ht (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm e)), ir hr]
  | node3 l a m b r il im ir =>
    rw [inorder] at ht
    rw [isin, inorder]
    obtain ⟨hl, hs, _, _⟩ := strict_split ht
    obtain ⟨hm, hr, _, _⟩ := strict_split hs
    split
    · next h => rw [search_left ht h, il hl]
    · next h =>
      split
      · next e => simp [e]
      · next e =>
        rw [search_right ht (lt_of_le_of_ne (le_of_not_gt h) (Ne.symm e))]
        split
        · next h' => rw [search_left hs h', im hm]
        · next h' =>
          split
          · next e' => simp [e']
          · next e' => rw [search_right hs (lt_of_le_of_ne (le_of_not_gt h') (Ne.symm e')), ir hr]

/-- Setting membership of x to the chosen bit subsumes insertion and deletion. -/
def Update (bit : Bool) (x : α) (before after : List α) : Prop :=
  Strict after ∧ ∀ z, z ∈ after ↔ if z = x then bit = true else z ∈ before

variable {bit : Bool}

theorem update_left (h : Strict (xs ++ a :: ys)) (hx : x < a)
    (hu : Update bit x xs zs) : Update bit x (xs ++ a :: ys) (zs ++ a :: ys) := by
  obtain ⟨_, hr, lo, hi⟩ := strict_split h
  have lo' : ∀ z ∈ zs, z < a := by
    intro z hz
    by_cases e : z = x
    · exact e.symm ▸ hx
    · exact lo z (by simpa [e] using (hu.2 z).mp hz)
  have hn : x ∉ ys := fun hxy => lt_asymm hx (hi x hxy)
  refine ⟨strict_join hu.1 hr lo' hi, ?_⟩
  intro z
  by_cases e : z = x
  · subst z
    simp [hu.2, hn, hx.ne]
  · simp [hu.2, e]

theorem update_right (h : Strict (xs ++ a :: ys)) (hx : a < x)
    (hu : Update bit x ys zs) : Update bit x (xs ++ a :: ys) (xs ++ a :: zs) := by
  obtain ⟨hl, _, lo, hi⟩ := strict_split h
  have hi' : ∀ z ∈ zs, a < z := by
    intro z hz
    by_cases e : z = x
    · exact e.symm ▸ hx
    · exact hi z (by simpa [e] using (hu.2 z).mp hz)
  have hn : x ∉ xs := fun hxx => lt_asymm hx (lo x hxx)
  refine ⟨strict_join hl hu.1 lo hi', ?_⟩
  intro z
  by_cases e : z = x
  · subst z
    simp [hu.2, hn, hx.ne']
  · simp [hu.2, e]

theorem update_same (h : Strict xs) (e : x ∈ xs) : Update true x xs xs := by
  refine ⟨h, fun z => ?_⟩
  by_cases hz : z = x <;> simp [hz, e]

theorem update_remove (h : Strict (xs ++ a :: ys)) :
    Update false a (xs ++ a :: ys) (xs ++ ys) := by
  obtain ⟨_, _, lo, hi⟩ := strict_split h
  have hl : a ∉ xs := fun h' => lt_irrefl _ (lo a h')
  have hr : a ∉ ys := fun h' => lt_irrefl _ (hi a h')
  refine ⟨h.sublist (((List.Sublist.refl ys).cons a).append_left xs), fun z => ?_⟩
  by_cases hz : z = a <;> simp [hz, hl, hr]

theorem ins_semantics (x : α) (h : Strict (inorder t)) :
    Update true x (inorder t) (inorder (treeI (ins x t))) := by
  induction t with
  | leaf => simp [Update, Strict, ins, treeI, inorder]
  | node2 l a r il ir =>
    rw [inorder] at h
    obtain ⟨hl, hr, _, _⟩ := strict_split h
    rw [ins, inorder]
    split
    · next hx =>
      have u := update_left h hx (il hl)
      cases e : ins x l <;> rw [e] at u <;> simpa [treeI, inorder] using u
    · next hx =>
      split
      · next e =>
        exact update_same h (by simp [e])
      · next e =>
        have u := update_right h (lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm e)) (ir hr)
        cases er : ins x r <;> rw [er] at u <;> simpa [treeI, inorder] using u
  | node3 l a m b r il im ir =>
    rw [inorder] at h
    obtain ⟨hl, hs, _, _⟩ := strict_split h
    obtain ⟨hm, hr, _, _⟩ := strict_split hs
    rw [ins, inorder]
    split
    · next hx =>
      have u := update_left h hx (il hl)
      cases e : ins x l <;> rw [e] at u <;> simpa [treeI, inorder] using u
    · next hx =>
      split
      · next e => exact update_same h (by simp [e])
      · next e =>
        have ax := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm e)
        split
        · next xb =>
          have u := update_right h ax (update_left hs xb (im hm))
          cases em : ins x m <;> rw [em] at u <;> simpa [treeI, inorder] using u
        · next xb =>
          split
          · next eb => exact update_same h (by simp [eb])
          · next eb =>
            have bx := lt_of_le_of_ne (le_of_not_gt xb) (Ne.symm eb)
            have u := update_right h ax (update_right hs bx (ir hr))
            cases er : ins x r <;> rw [er] at u <;> simpa [treeI, inorder] using u

theorem del_semantics (x : α) {n : ℕ} (ht : AtHeight t n) (h : Strict (inorder t)) :
    Update false x (inorder t) (inorder (treeD (del x t))) := by
  induction t generalizing n with
  | leaf => simp [Update, Strict, del, treeD, inorder]
  | node2 l a r il ir =>
    obtain ⟨k, rfl, hl, hr⟩ := ht.parts₂
    rw [inorder] at h
    obtain ⟨sl, sr, _, _⟩ := strict_split h
    cases k with
    | zero =>
      rw [hl.zero, hr.zero, del]
      simp only [isLeaf, Bool.and_self, if_true]
      split
      · next e => simp [Update, Strict, e, inorder, treeD]
      · next e =>
        refine ⟨by simp [Strict, inorder, treeD], ?_⟩
        intro z
        by_cases ez : z = x <;> simp [ez, e, treeD, inorder]
    | succ k =>
      simp only [del, hl.not_leaf, Bool.false_and, Bool.false_eq_true, if_false, inorder]
      split
      · next xa => rw [node21_inorder]; exact update_left h xa (il hl sl)
      · next xa =>
        split
        · next e =>
          rw [node22_inorder, split_min_inorder a hr, e]
          exact update_remove h
        · next e =>
          rw [node22_inorder]
          exact update_right h (lt_of_le_of_ne (le_of_not_gt xa) (Ne.symm e)) (ir hr sr)
  | node3 l a m b r il im ir =>
    obtain ⟨k, rfl, hl, hm, hr⟩ := ht.parts₃
    rw [inorder] at h
    obtain ⟨sl, ss, _, _⟩ := strict_split h
    obtain ⟨sm, sr, _, _⟩ := strict_split ss
    cases k with
    | zero =>
      rw [hl.zero, hm.zero, hr.zero] at h
      rw [hl.zero, hm.zero, hr.zero, del]
      simp only [isLeaf, Bool.and_self, if_true]
      have ab : a < b := by simpa [Strict, inorder] using h
      split_ifs with ea eb
      · refine ⟨by simp [Strict, inorder, treeD], ?_⟩
        intro z
        by_cases ez : z = a <;> simp [ez, ea, ab.ne, treeD, inorder]
      · refine ⟨by simp [Strict, inorder, treeD], ?_⟩
        intro z
        by_cases ez : z = b <;> simp [ez, eb, ab.ne', treeD, inorder]
      · refine ⟨h, ?_⟩
        intro z
        by_cases ez : z = x <;> simp [ez, ea, eb, treeD, inorder]
    | succ k =>
      simp only [del, hl.not_leaf, Bool.false_and, Bool.false_eq_true, if_false, inorder]
      split
      · next xa => rw [node31_inorder]; exact update_left h xa (il hl sl)
      · next xa =>
        split
        · next ea =>
          have e : (split_min a m).1 :: (inorder (treeD (split_min a m).2) ++ b :: inorder r) =
              inorder m ++ b :: inorder r := by
            rw [← List.cons_append, split_min_inorder a hm]
          rw [node32_inorder, e, ea]
          exact update_remove h
        · next ea =>
          have ax := lt_of_le_of_ne (le_of_not_gt xa) (Ne.symm ea)
          split
          · next xb =>
            rw [node32_inorder]
            exact update_right h ax (update_left ss xb (im hm sm))
          · next xb =>
            split
            · next eb =>
              rw [node33_inorder, split_min_inorder b hr, eb]
              exact update_right h (eb ▸ ax) (update_remove ss)
            · next eb =>
              rw [node33_inorder]
              have bx := lt_of_le_of_ne (le_of_not_gt xb) (Ne.symm eb)
              exact update_right h ax (update_right ss bx (ir hr sr))

theorem search_correct (x : α) (h : Valid t) : isin t x = true ↔ x ∈ keys t :=
  isin_iff x h.2

theorem insert_correct (x : α) (h : Valid t) :
    Valid (insert x t) ∧ keys (insert x t) = keys t ∪ {x} := by
  have u := ins_semantics x h.2
  refine ⟨⟨complete_insert x h.1, u.1⟩, ?_⟩
  ext z
  by_cases e : z = x <;> simp [keys, insert, u.2, e]

theorem delete_correct (x : α) (h : Valid t) :
    Valid (delete x t) ∧ keys (delete x t) = keys t \ {x} := by
  have u := del_semantics x (show AtHeight t (height t) from ⟨h.1, rfl⟩) h.2
  refine ⟨⟨complete_delete x h.1, u.1⟩, ?_⟩
  ext z
  by_cases e : z = x <;> simp [keys, delete, u.2, e]

theorem valid_leaf : Valid (leaf : Tree23 α) := ⟨trivial, List.Pairwise.nil⟩

theorem valid_of_list (xs : List α) (h : Strict xs) : Valid (tree23_of_list xs) :=
  ⟨complete_tree23_of_list xs, by rwa [inorder_tree23_of_list]⟩

end FunctionalAlgorithms.TwoThreeTrees

namespace FunctionalAlgorithms.TwoThreeTrees

open AbstractDataTypes
variable {α : Type*} [LinearOrder α]

def ops : SetOps α (Tree23 α) := ⟨.leaf, insert, delete, isin⟩

def model : Model (Tree23 α) (Set α) := ⟨keys, Valid⟩

theorem implements_set : SetSpec (ops (α := α)) model where
  empty_inv := valid_leaf (α := α)
  empty := keys_leaf (α := α)
  insert_inv k _ ht := (insert_correct k ht).1
  insert k _ ht := (insert_correct k ht).2
  delete_inv k _ ht := (delete_correct k ht).1
  delete k _ ht := (delete_correct k ht).2
  isin _ k ht := search_correct k ht

/-- All finite update histories have the same membership observations
on the unbalanced search tree and on the complete 2-3 tree. -/
theorem agrees_with_bst (es : List (Edit α)) (k : α) :
    query ops es k = query Unbalanced.ops es k :=
  representation_independent implements_set Unbalanced.implements_set es k

end FunctionalAlgorithms.TwoThreeTrees
