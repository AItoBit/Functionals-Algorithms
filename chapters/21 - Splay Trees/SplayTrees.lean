import BinarySearchTrees
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith

/-!
# Chapter 21. Splay trees

The search path records the last nonempty node and its surrounding context.
Rotations consume paths two edges at a time as in Figure 21.1. Counting
these combinations gives the call counts in Appendix B.7. A rightmost
search uses the same rotations without making any key comparisons.
-/

namespace FunctionalAlgorithms.SplayTrees
open FunctionalAlgorithms.BinaryTrees
open FunctionalAlgorithms.BinarySearchTrees (bst bst_iff_sorted sorted sorted_split sorted_snoc
  sorted_cons ins_list del_list mem_ins_list mem_del_list sorted_ins_list sorted_del_list)
open FunctionalAlgorithms.BinaryTrees.Tree (leaf node)
local notation "STree" => FunctionalAlgorithms.BinaryTrees.Tree
variable {α : Type*}

structure Top (α : Type*) where
  l : STree α
  key : α
  r : STree α
  deriving Repr

def Top.tree (t : Top α) := node t.l t.key t.r

inductive Path (α : Type*) where
  | here (l : STree α) (a : α) (r : STree α)
  | L (p : Path α) (b : α) (r : STree α)
  | R (l : STree α) (b : α) (p : Path α)
  deriving Repr

namespace Path

def source : Path α → STree α
  | here l a r => node l a r
  | L p b r => node p.source b r
  | R l b p => node l b p.source

def focus : Path α → Top α
  | here l a r => ⟨l,a,r⟩
  | L p _ _ | R _ _ p => p.focus

def before : Path α → List α
  | here l _ _ => inorder l
  | L p _ _ => p.before
  | R l a p => inorder l ++ a :: p.before

def after : Path α → List α
  | here _ _ r => inorder r
  | L p a r => p.after ++ a :: inorder r
  | R _ _ p => p.after

/-- Single zig, double zig-zig and zig-zag rotations, including mirrors. -/
def rotate : Path α → Top α
  | here l a r => ⟨l,a,r⟩
  | L (here l a m) b r => ⟨l,a,node m b r⟩
  | R l a (here m b r) => ⟨node l a m,b,r⟩
  | L (L p a b) c d =>
      let q := p.rotate
      ⟨q.l,q.key,node q.r a (node b c d)⟩
  | L (R a b p) c d =>
      let q := p.rotate
      ⟨node a b q.l,q.key,node q.r c d⟩
  | R a b (L p c d) =>
      let q := p.rotate
      ⟨node a b q.l,q.key,node q.r c d⟩
  | R a b (R c d p) =>
      let q := p.rotate
      ⟨node (node a b c) d q.l,q.key,q.r⟩

def steps : Path α → ℕ
  | here _ _ _ | L (here _ _ _) _ _ | R _ _ (here _ _ _) => 1
  | L (L p _ _) _ _ | L (R _ _ p) _ _ | R _ _ (L p _ _) | R _ _ (R _ _ p) => p.steps + 1

theorem decompose (p : Path α) :
    inorder p.source = p.before ++ p.focus.key :: p.after := by
  induction p <;> simp [source, inorder, before, focus, after, *]

theorem rotated (p : Path α) :
    inorder p.rotate.l = p.before ∧ p.rotate.key = p.focus.key ∧ inorder p.rotate.r = p.after := by
  induction p using rotate.induct <;>
    simp_all [rotate, focus, before, after, inorder]

theorem inorder_rotate (p : Path α) : inorder p.rotate.tree = inorder p.source := by
  obtain ⟨h₁,h₂,h₃⟩ := p.rotated
  rw [Top.tree, inorder, h₁, h₂, h₃, decompose]

theorem size_rotate (p : Path α) : size1 p.rotate.tree = size1 p.source := by
  rw [size1_eq, size1_eq, ← length_inorder, ← length_inorder, inorder_rotate]

theorem focus_mem (p : Path α) : p.focus.key ∈ set_tree p.source := by
  rw [← mem_inorder, decompose]
  simp

end Path
open Path

/-- A missing child ends the search at its parent. -/
def seek (test : α → Ordering) (l : STree α) (a : α) (r : STree α) : Path α :=
  match test a with
  | .lt =>
    match l with
    | leaf => here leaf a r
    | node s b t => L (seek test s b t) a r
  | .eq => here l a r
  | .gt =>
    match r with
    | leaf => here l a leaf
    | node s b t => R l a (seek test s b t)
termination_by size l + size r
decreasing_by all_goals simp only [size]; omega

theorem source_seek (test : α → Ordering) (l : STree α) (a : α) (r : STree α) :
    (seek test l a r).source = node l a r := by
  induction l,a,r using seek.induct test <;> rw [seek.eq_def] <;> simp_all [source]

def access (test : α → Ordering) : STree α → STree α
  | leaf => leaf
  | node l a r => (seek test l a r).rotate.tree

def Taccess (test : α → Ordering) : STree α → ℕ
  | leaf => 1
  | node l a r => (seek test l a r).steps

theorem inorder_access (test : α → Ordering) (t : STree α) :
    inorder (access test t) = inorder t := by
  cases t with
  | leaf => rfl
  | node l a r => rw [access, inorder_rotate, source_seek]

theorem size_access (test : α → Ordering) (t : STree α) : size (access test t) = size t := by
  rw [← length_inorder, ← length_inorder, inorder_access]

theorem access_leaf (test : α → Ordering) (t : STree α) : access test t = leaf ↔ t = leaf := by
  cases t <;> simp [access, Top.tree]

def lastSearch : α → Ordering := fun _ => .gt

def splay_max (t : STree α) := access lastSearch t
def Tsplay_max (t : STree α) := Taccess lastSearch t

theorem last_after (l : STree α) (a : α) (r : STree α) :
    (seek lastSearch l a r).after = [] := by
  induction l,a,r using seek.induct lastSearch <;> rw [seek.eq_def] <;>
    simp_all [lastSearch, after, inorder]

theorem splay_max_spec {t l r : STree α} {a : α} (e : splay_max t = node l a r) :
    inorder l ++ [a] = inorder t ∧ r = leaf := by
  cases t with
  | leaf => contradiction
  | node u b v =>
    have hr := (rotated (seek lastSearch u b v)).2.2
    rw [last_after] at hr
    simp only [splay_max, access, Top.tree, node.injEq] at e
    rw [e.2.2] at hr
    have rr : r = leaf := by cases r <;> simp_all [inorder]
    have eq := inorder_access lastSearch (node u b v)
    rw [access, Top.tree, e.1, e.2.1, e.2.2, inorder, hr] at eq
    exact ⟨eq,rr⟩

variable [LinearOrder α]
def direction (x a : α) : Ordering :=
  if x < a then .lt else if x = a then .eq else .gt

def splay (x : α) (t : STree α) := access (direction x) t
def Tsplay (x : α) (t : STree α) := Taccess (direction x) t

theorem inorder_splay (x : α) (t : STree α) : inorder (splay x t) = inorder t :=
  inorder_access _ _

theorem size_splay (x : α) (t : STree α) : size (splay x t) = size t := size_access _ _

theorem splay_bst (x : α) {t : STree α} (h : bst t) : bst (splay x t) := by
  rwa [bst_iff_sorted, inorder_splay, ← bst_iff_sorted]

theorem go_lt {x a : α} : direction x a = .lt ↔ x < a := by
  unfold direction
  split_ifs <;> simp_all

theorem go_eq {x a : α} : direction x a = .eq ↔ x = a := by
  unfold direction
  split_ifs <;> simp_all [ne_of_lt]

theorem go_gt {x a : α} : direction x a = .gt ↔ a < x := by
  unfold direction
  rcases lt_trichotomy x a with h|rfl|h
  · simp [h, h.le]
  · simp
  · simp [h.not_gt, h.ne', h]

theorem seek_bounds (x : α) (l : STree α) (a : α) (r : STree α) (h : bst (node l a r)) :
    (∀ y ∈ (seek (direction x) l a r).before, y < x) ∧
    (∀ y ∈ (seek (direction x) l a r).after, x < y) := by
  induction l,a,r using seek.induct (direction x) with
  | case1 a r e =>
    rw [seek.eq_def, e]
    simp only [before, after, inorder, List.not_mem_nil, false_implies, implies_true, true_and]
    exact fun y hy => lt_trans (go_lt.mp e) (h.2.1 y (mem_inorder.mp hy))
  | case2 a r e s b t ih =>
    rw [seek.eq_def, e]
    have hi := ih h.2.2.1
    refine ⟨hi.1, ?_⟩
    simp only [after, List.mem_append, List.mem_cons]
    intro y hy
    rcases hy with hy|rfl|hy
    · exact hi.2 y hy
    · exact go_lt.mp e
    · exact lt_trans (go_lt.mp e) (h.2.1 y (mem_inorder.mp hy))
  | case3 l a r e =>
    rw [seek.eq_def, e]
    have he := go_eq.mp e
    subst x
    exact ⟨fun y hy => h.1 y (mem_inorder.mp hy),fun y hy => h.2.1 y (mem_inorder.mp hy)⟩
  | case4 l a e =>
    rw [seek.eq_def, e]
    simp only [before, after, inorder, List.not_mem_nil, false_implies, implies_true, and_true]
    exact fun y hy => lt_trans (h.1 y (mem_inorder.mp hy)) (go_gt.mp e)
  | case5 l a e s b t ih =>
    rw [seek.eq_def, e]
    have hi := ih h.2.2.2
    refine ⟨?_,hi.2⟩
    simp only [before, List.mem_append, List.mem_cons]
    intro y hy
    rcases hy with hy|rfl|hy
    · exact lt_trans (h.1 y (mem_inorder.mp hy)) (go_gt.mp e)
    · exact go_gt.mp e
    · exact hi.1 y hy

theorem bounds_of_splay {x a : α} {t l r : STree α} (h : bst t) (e : splay x t = node l a r) :
    (∀ y ∈ inorder l, y < x) ∧ (∀ y ∈ inorder r, x < y) := by
  cases t with
  | leaf => contradiction
  | node u b v =>
    simp only [splay, access, Top.tree, node.injEq] at e
    rw [← e.1, ← e.2.2, (rotated _).1, (rotated _).2.2]
    exact seek_bounds x u b v h

theorem sorted_replacement {x a : α} {t l r : STree α} (h : sorted (inorder t))
    (e : splay x t = node l a r) : sorted (inorder l ++ x :: inorder r) := by
  obtain ⟨hl,hr⟩ := bounds_of_splay ((bst_iff_sorted t).mpr h) e
  rw [← inorder_splay x t, e, inorder, sorted_split, sorted_snoc, sorted_cons] at h
  rw [sorted_split, sorted_snoc, sorted_cons]
  exact ⟨⟨h.1.1,hl⟩,hr,h.2.2⟩

theorem root_iff {x a : α} {t l r : STree α} (h : bst t) (e : splay x t = node l a r) :
    x ∈ inorder t ↔ x = a := by
  obtain ⟨hl,hr⟩ := bounds_of_splay h e
  have hn : x ∉ inorder l := fun hx => (lt_irrefl _) (hl _ hx)
  have hn' : x ∉ inorder r := fun hx => (lt_irrefl _) (hr _ hx)
  rw [← inorder_splay x t, e, inorder]
  simp [hn,hn']

def isin (t : STree α) (x : α) : Bool :=
  match splay x t with
  | leaf => false
  | node _ a _ => decide (x = a)

def insert (x : α) (t : STree α) : STree α :=
  match splay x t with
  | leaf => node leaf x leaf
  | node l a r =>
    if x < a then node l x (node leaf a r)
    else if x = a then node l a r
    else node (node l a leaf) x r

def join (l r : STree α) : STree α :=
  match splay_max l with
  | leaf => r
  | node u m _ => node u m r

def delete (x : α) (t : STree α) : STree α :=
  match splay x t with
  | leaf => leaf
  | node l a r => if x = a then join l r else node l a r

theorem isin_correct (x : α) {t : STree α} (h : sorted (inorder t)) :
    isin t x = true ↔ x ∈ inorder t := by
  unfold isin
  cases e : splay x t with
  | leaf => rw [(access_leaf _ _).mp e]; simp [inorder]
  | node l a r => simp [root_iff ((bst_iff_sorted _).mpr h) e]

omit [LinearOrder α] in
theorem inorder_join (l r : STree α) : inorder (join l r) = inorder l ++ inorder r := by
  unfold join
  cases e : splay_max l with
  | leaf => rw [(access_leaf _ _).mp e]; simp [inorder]
  | node u a v =>
    rw [← (splay_max_spec e).1]
    simp [inorder]

private theorem insert_between (x : α) {ls rs : List α}
    (hl : ∀ y ∈ ls, y < x) (hr : ∀ y ∈ rs, x < y) :
    ins_list x (ls ++ rs) = ls ++ x :: rs := by
  induction ls with
  | nil =>
    cases rs with
    | nil => rfl
    | cons a rs => simp [ins_list, hr a List.mem_cons_self]
  | cons a ls ih =>
    have h := hl a List.mem_cons_self
    simp [ins_list, h.not_gt, h.ne', ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))]

theorem inorder_insert (x : α) {t : STree α} (h : sorted (inorder t)) :
    inorder (insert x t) = ins_list x (inorder t) := by
  unfold insert
  cases e : splay x t with
  | leaf => rw [(access_leaf _ _).mp e]; rfl
  | node l a r =>
    obtain ⟨hl,hr⟩ := bounds_of_splay ((bst_iff_sorted _).mpr h) e
    rw [← inorder_splay x t, e, inorder]
    rcases lt_trichotomy x a with hxa|rfl|hxa
    · have h' : ∀ y ∈ a :: inorder r, x < y := List.forall_mem_cons.mpr ⟨hxa,hr⟩
      simp [hxa, inorder, insert_between x hl h']
    · rw [BinarySearchTrees.ins_list_split x (sorted_snoc.mpr
        ⟨(sorted_snoc.mp (sorted_split.mp (show sorted (inorder l ++ x :: inorder r) by
           rw [← inorder, ← e, inorder_splay]; exact h)).1).1, hl⟩)]
      simp [inorder,ins_list]
    · have h' : ∀ y ∈ inorder l ++ [a], y < x := by
        intro y hy
        rcases List.mem_append.mp hy with hy|hy
        · exact hl _ hy
        · rwa [List.mem_singleton.mp hy]
      have he := insert_between x h' hr
      simp only [List.append_assoc, List.singleton_append] at he
      simp [hxa.not_gt,hxa.ne',inorder,he]

theorem inorder_delete (x : α) {t : STree α} (h : sorted (inorder t)) :
    inorder (delete x t) = del_list x (inorder t) := by
  unfold delete
  cases e : splay x t with
  | leaf => rw [(access_leaf _ _).mp e]; rfl
  | node l a r =>
    have ht := (bst_iff_sorted _).mpr h
    obtain ⟨hl,_⟩ := bounds_of_splay ht e
    dsimp only
    split
    · next he =>
        have hn : x ∉ inorder l := fun hx => (lt_irrefl _) (hl x hx)
        subst a
        rw [← inorder_splay x t, e, inorder, inorder_join, del_list, List.erase_append_right _ hn]
        simp
    · next he =>
        rw [del_list, List.erase_of_not_mem (mt (root_iff ht e).mp he), ← e, inorder_splay]

theorem bst_insert (x : α) {t : STree α} (h : bst t) : bst (insert x t) := by
  rw [bst_iff_sorted, inorder_insert x ((bst_iff_sorted _).mp h)]
  exact sorted_ins_list _ ((bst_iff_sorted _).mp h)

theorem bst_delete (x : α) {t : STree α} (h : bst t) : bst (delete x t) := by
  rw [bst_iff_sorted, inorder_delete x ((bst_iff_sorted _).mp h)]
  exact sorted_del_list _ ((bst_iff_sorted _).mp h)

/-! ## Paths to present keys -/

theorem replay (p : Path α) (h : bst p.source) :
    (match p.source with
      | leaf => False
      | node l a r => seek (direction p.focus.key) l a r = p) := by
  induction p with
  | here l a r =>
    simp only [source, focus]
    rw [seek.eq_def, go_eq.mpr rfl]
  | L p b r ih =>
    rw [source, bst] at h
    specialize ih h.2.2.1
    have hl := go_lt.mpr (h.1 _ p.focus_mem)
    simp only [source, focus]
    rw [seek.eq_def, hl]
    cases he : p.source with
    | leaf => rw [he] at ih; contradiction
    | node l a t => rw [he] at ih; simp only [ih]
  | R l b p ih =>
    rw [source, bst] at h
    specialize ih h.2.2.2
    have hr := go_gt.mpr (h.2.1 _ p.focus_mem)
    simp only [source, focus]
    rw [seek.eq_def, hr]
    cases he : p.source with
    | leaf => rw [he] at ih; contradiction
    | node s a t => rw [he] at ih; simp only [ih]

omit [LinearOrder α] in
theorem path_to_subtree {l r t : STree α} {x : α} (hu : node l x r ∈ subtrees t) :
    ∃ p : Path α, p.source = t ∧ p.focus = ⟨l,x,r⟩ := by
  induction t with
  | leaf => simp [subtrees] at hu
  | node s a v ihs ihv =>
    simp only [subtrees, Set.mem_union, Set.mem_singleton_iff] at hu
    rcases hu with (h|h)|h
    · exact ⟨here l x r,h,rfl⟩
    · obtain ⟨p,hp,hf⟩ := ihs h
      exact ⟨L p a v,by rw [source,hp],hf⟩
    · obtain ⟨p,hp,hf⟩ := ihv h
      exact ⟨R s a p,by rw [source,hp],hf⟩

/-- Lemma 21.3. Searching for the final key retraces the entire path. -/
theorem splay_witness (x : α) {t : STree α} (hn : t ≠ leaf) (h : bst t) :
    ∃ y ∈ set_tree t, splay y t = splay x t ∧ Tsplay y t = Tsplay x t := by
  cases t with
  | leaf => contradiction
  | node l a r =>
    let p := seek (direction x) l a r
    have he : p.source = node l a r := source_seek _ _ _ _
    have hr := replay p (by rwa [he])
    rw [he] at hr
    change seek (direction p.focus.key) l a r = p at hr
    refine ⟨p.focus.key, by rw [← he]; exact p.focus_mem, ?_⟩
    simp only [splay, Tsplay, access, Taccess, hr]
    exact ⟨rfl,rfl⟩


end FunctionalAlgorithms.SplayTrees

namespace FunctionalAlgorithms.SplayTrees
open FunctionalAlgorithms.BinaryTrees
open FunctionalAlgorithms.BinarySearchTrees (bst)
open FunctionalAlgorithms.BinaryTrees.Tree (leaf node)
local notation "STree" => FunctionalAlgorithms.BinaryTrees.Tree
open Path
variable {α : Type*}

/-! ## 21.3. Amortized analysis -/

noncomputable def rank (t : STree α) : ℝ := Real.logb 2 (size1 t)

noncomputable def potential : STree α → ℝ
  | leaf => 0
  | node l a r => rank (node l a r) + potential l + potential r

theorem size1_pos (t : STree α) : 0 < size1 t := by rw [size1_eq]; omega

theorem rank_mono {s t : STree α} (h : size1 s ≤ size1 t) : rank s ≤ rank t := by
  exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast size1_pos s)
    (by exact_mod_cast h)

theorem rank_eq {s t : STree α} (h : size1 s = size1 t) : rank s = rank t := by
  rw [rank, rank, h]

theorem rank_node (l : STree α) (a : α) (r : STree α) : 1 ≤ rank (node l a r) := by
  rw [rank, ← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
  apply Real.logb_le_logb_of_le (by norm_num) (by norm_num)
  exact_mod_cast (show 2 ≤ size1 (node l a r) by
    rw [size1]; have := size1_pos l; have := size1_pos r; omega)

/-- The only logarithmic estimate needed by double rotations. -/
theorem rank_pair (s t u : STree α) (h : size1 s + size1 t ≤ size1 u) :
    1 + rank s + rank t ≤ 2 * rank u := by
  have hs : 0 < (size1 s : ℝ) := by exact_mod_cast size1_pos s
  have ht : 0 < (size1 t : ℝ) := by exact_mod_cast size1_pos t
  have hl : (size1 s : ℝ) + size1 t ≤ size1 u := by exact_mod_cast h
  have he : 2 * (size1 s : ℝ) * size1 t ≤ (size1 u : ℝ)^2 := by
    nlinarith [sq_le_sq' (show -(size1 u : ℝ) ≤ (size1 s : ℝ) + size1 t by
      linarith) hl]
  have hb := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) he
  rw [Real.logb_mul (by positivity) ht.ne', Real.logb_mul (by norm_num) hs.ne',
    Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hb
  norm_num [rank] at hb ⊢
  exact hb

theorem rank_leaf : rank (leaf : STree α) = 0 := by simp [rank, size1]

/-- Every nonempty path obeys the access lemma, independently of key order.
The proof groups the four double rotations by their logarithmic estimates. -/
theorem path_bound (p : Path α) :
    (p.steps : ℝ) + potential p.rotate.tree - potential p.source ≤
      3 * (rank p.source - rank p.focus.tree) + 1 := by
  have root := rank_eq p.size_rotate
  induction p using Path.rotate.induct with
  | case1 => simp [rotate, focus, Top.tree, steps, source]
  | case2 l a m b r =>
    have h₁ : rank (node m b r) ≤ rank (node (node l a m) b r) :=
      rank_mono (by simp only [size1]; omega)
    have h₂ : rank (node l a m) ≤ rank (node (node l a m) b r) :=
      rank_mono (by simp only [size1]; omega)
    simp only [rotate, focus, Top.tree, steps, source, potential, Nat.cast_one] at root ⊢
    linarith
  | case3 l a m b r =>
    have h₁ : rank (node l a m) ≤ rank (node l a (node m b r)) :=
      rank_mono (by simp only [size1]; omega)
    have h₂ : rank (node m b r) ≤ rank (node l a (node m b r)) :=
      rank_mono (by simp only [size1]; omega)
    simp only [rotate, focus, Top.tree, steps, source, potential, Nat.cast_one] at root ⊢
    linarith
  | case4 p a b c d ih =>
    specialize ih (rank_eq p.size_rotate)
    have hs := p.size_rotate
    rw [Top.tree, size1] at hs
    have hr := rank_eq p.size_rotate
    have hh := rank_pair p.source (node b c d) (node (node p.source a b) c d)
      (by simp only [size1]; omega)
    have h₁ : rank (node p.rotate.r a (node b c d)) ≤ rank (node (node p.source a b) c d) :=
      rank_mono (by simp only [size1]; omega)
    have h₂ : rank p.source ≤ rank (node p.source a b) :=
      rank_mono (by simp only [size1]; omega)
    simp only [rotate, focus, Top.tree, steps, source, potential, Nat.cast_add, Nat.cast_one]
      at root hr ih ⊢
    linarith
  | case5 a b p c d ih =>
    specialize ih (rank_eq p.size_rotate)
    have hs := p.size_rotate
    rw [Top.tree, size1] at hs
    have hr := rank_eq p.size_rotate
    have hh := rank_pair (node a b p.rotate.l) (node p.rotate.r c d)
      (node (node a b p.source) c d) (by simp only [size1]; omega)
    have h₁ : rank p.source ≤ rank (node (node a b p.source) c d) :=
      rank_mono (by simp only [size1]; omega)
    have h₂ : rank p.source ≤ rank (node a b p.source) :=
      rank_mono (by simp only [size1]; omega)
    simp only [rotate, focus, Top.tree, steps, source, potential, Nat.cast_add, Nat.cast_one]
      at root hr ih ⊢
    linarith
  | case6 a b p c d ih =>
    specialize ih (rank_eq p.size_rotate)
    have hs := p.size_rotate
    rw [Top.tree, size1] at hs
    have hr := rank_eq p.size_rotate
    have hh := rank_pair (node a b p.rotate.l) (node p.rotate.r c d)
      (node a b (node p.source c d)) (by simp only [size1]; omega)
    have h₁ : rank p.source ≤ rank (node a b (node p.source c d)) :=
      rank_mono (by simp only [size1]; omega)
    have h₂ : rank p.source ≤ rank (node p.source c d) :=
      rank_mono (by simp only [size1]; omega)
    simp only [rotate, focus, Top.tree, steps, source, potential, Nat.cast_add, Nat.cast_one]
      at root hr ih ⊢
    linarith
  | case7 a b c d p ih =>
    specialize ih (rank_eq p.size_rotate)
    have hs := p.size_rotate
    rw [Top.tree, size1] at hs
    have hr := rank_eq p.size_rotate
    have hh := rank_pair (node a b c) p.source (node a b (node c d p.source))
      (by simp only [size1]; omega)
    have h₁ : rank (node (node a b c) d p.rotate.l) ≤ rank (node a b (node c d p.source)) :=
      rank_mono (by simp only [size1]; omega)
    have h₂ : rank p.source ≤ rank (node c d p.source) :=
      rank_mono (by simp only [size1]; omega)
    simp only [rotate, focus, Top.tree, steps, source, potential, Nat.cast_add, Nat.cast_one]
      at root hr ih ⊢
    linarith

theorem access_nonempty (go : α → Ordering) {t : STree α} (h : t ≠ leaf) :
    (Taccess go t : ℝ) + potential (access go t) - potential t ≤ 3 * (rank t - 1) + 1 := by
  cases t with
  | leaf => contradiction
  | node l a r =>
    let p := seek go l a r
    have hh := path_bound p
    have he : p.source = node l a r := source_seek _ _ _ _
    rw [he] at hh
    exact hh.trans (by have hr : 1 ≤ rank p.focus.tree := rank_node _ _ _; linarith)

theorem access_bound (go : α → Ordering) (t : STree α) :
    (Taccess go t : ℝ) + potential (access go t) - potential t ≤ 3 * rank t + 1 := by
  by_cases h : t = leaf
  · subst t; simp [Taccess, access, rank_leaf]
  · linarith [access_nonempty go h]

noncomputable def Asplay_max (t : STree α) : ℝ :=
  (Tsplay_max t : ℝ) + potential (splay_max t) - potential t

theorem Asplay_max_nonempty {t : STree α} (h : t ≠ leaf) :
    Asplay_max t ≤ 3 * (rank t - 1) + 1 := access_nonempty lastSearch h

theorem Asplay_max_bound (t : STree α) :
    Asplay_max t ≤ 3 * rank t + 1 := access_bound lastSearch t

/-- Adding one external leaf makes the external size at most twice as large. -/
theorem rank_increment (s t : STree α) (h : size1 s ≤ size1 t + 1) :
    rank s ≤ rank t + 1 := by
  have ht := size1_pos t
  have hh : (size1 s : ℝ) ≤ (size1 t : ℝ) * 2 := by
    exact_mod_cast (show size1 s ≤ size1 t * 2 by omega)
  have he := Real.logb_le_logb_of_le (b := 2) (by norm_num)
    (show 0 < (size1 s : ℝ) by exact_mod_cast size1_pos s) hh
  rw [Real.logb_mul (by exact_mod_cast ht.ne') (by norm_num),
    Real.logb_self_eq_one (by norm_num)] at he
  exact he

theorem rank_single (a : α) : rank (node leaf a leaf) = 1 := by
  rw [rank, size1, size1, Nat.cast_add, Nat.cast_one, one_add_one_eq_two]
  exact Real.logb_self_eq_one (by norm_num)

variable [LinearOrder α]

noncomputable def Asplay (x : α) (t : STree α) : ℝ :=
  (Tsplay x t : ℝ) + potential (splay x t) - potential t

/-- Theorem 21.1. The source subtree where the search succeeds contributes
its own rank, giving the sharper bound for successful searches. -/
theorem splay_access {l r t : STree α} {x : α} (h : bst t) (hx : node l x r ∈ subtrees t) :
    Asplay x t ≤ 3 * (rank t - rank (node l x r)) + 1 := by
  obtain ⟨p,hp,hf⟩ := path_to_subtree hx
  have hr := replay p (by rwa [hp])
  have hd := path_bound p
  cases t with
  | leaf => simp [subtrees] at hx
  | node u b v =>
    rw [hp, hf] at hr hd
    change seek (direction x) u b v = p at hr
    rw [Asplay, Tsplay, Taccess, splay, access, hr]
    exact hd

/-- Corollary 21.2, valid for every nonempty tree even on misses. -/
theorem Asplay_nonempty (x : α) {t : STree α} (hn : t ≠ leaf) :
    Asplay x t ≤ 3 * (rank t - 1) + 1 := access_nonempty (direction x) hn

theorem Asplay_present {x : α} {t : STree α} (hx : x ∈ set_tree t) :
    Asplay x t ≤ 3 * (rank t - 1) + 1 :=
  Asplay_nonempty x (by intro h; simp [h, set_tree] at hx)

/-- Corollary 21.4. No ordering premise is needed by the potential estimate. -/
theorem Asplay_bound (x : α) (t : STree α) :
    Asplay x t ≤ 3 * rank t + 1 := access_bound (direction x) t

def Tinsert (x : α) : STree α → ℕ
  | leaf => 1
  | node l a r => 1 + Tsplay x (node l a r)

def Tjoin : STree α → ℕ
  | leaf => 0
  | node l a r => Tsplay_max (node l a r)

def Tdelete (x : α) : STree α → ℕ
  | leaf => 1
  | node l a r =>
    1 + Tsplay x (node l a r) +
      (match splay x (node l a r) with
       | leaf => 0
       | node u b _ => if x = b then Tjoin u else 0)

theorem rank_splay (x : α) (t : STree α) : rank (splay x t) = rank t :=
  rank_eq (by rw [size1_eq, size1_eq, size_splay])

/-- Lemma 21.5. -/
theorem insert_bound (x : α) (t : STree α) :
    (Tinsert x t : ℝ) + potential (insert x t) - potential t ≤ 4 * rank t + 3 := by
  cases t with
  | leaf =>
    rw [Tinsert,Nat.cast_one]
    change (1:ℝ) + potential (node leaf x leaf) - potential leaf ≤ 4 * rank leaf + 3
    rw [potential, potential, rank_leaf, rank_single]
    norm_num [potential]
  | node u b v =>
    have h := Asplay_bound x (node u b v)
    have he := rank_splay x (node u b v)
    rw [Asplay] at h
    rw [Tinsert,Nat.cast_add,Nat.cast_one,insert]
    cases e : splay x (node u b v) with
    | leaf => have := (access_leaf _ _).mp e; contradiction
    | node l a r =>
      rw [e, potential] at h
      rw [e] at he
      dsimp only
      split
      · have hr := rank_increment (node l x (node leaf a r)) (node l a r)
          (by simp only [size1]; omega)
        have hr' : rank (node leaf a r) ≤ rank (node l a r) :=
          rank_mono (by simp only [size1]; have := size1_pos l; omega)
        rw [potential,potential,potential]
        linarith
      · split
        · rw [potential]
          linarith [rank_node u b v]
        · have hl := rank_increment (node (node l a leaf) x r) (node l a r)
            (by simp only [size1]; omega)
          have hl' : rank (node l a leaf) ≤ rank (node l a r) :=
            rank_mono (by simp only [size1]; have := size1_pos r; omega)
          rw [potential,potential,potential]
          linarith

omit [LinearOrder α] in
theorem join_bound (l : STree α) (a : α) (r : STree α) :
    (Tjoin l : ℝ) + potential (join l r) - potential (node l a r) ≤ 3 * rank (node l a r) + 1 := by
  cases l with
  | leaf =>
    rw [Tjoin,Nat.cast_zero]
    change (0:ℝ) + potential r - potential (node leaf a r) ≤ _
    rw [potential, potential]
    linarith [rank_node leaf a r]
  | node u b v =>
    have h := Asplay_max_bound (node u b v)
    rw [Asplay_max] at h
    rw [Tjoin,join]
    cases e : splay_max (node u b v) with
    | leaf => have := (access_leaf _ _).mp e; contradiction
    | node p m q =>
      have hq := (splay_max_spec e).2
      subst q
      have hs : size1 (node p m leaf) = size1 (node u b v) := by
        rw [← e,size1_eq,size1_eq]
        exact congrArg (· + 1) (size_access lastSearch _)
      have hr : rank (node p m r) ≤ rank (node (node u b v) a r) :=
        rank_mono (by simp only [size1] at hs ⊢; omega)
      have he : rank (node u b v) ≤ rank (node (node u b v) a r) :=
        rank_mono (by simp only [size1]; omega)
      have hp := rank_eq hs
      rw [e,potential,potential.eq_1] at h
      dsimp only
      rw [potential, potential.eq_2 (node u b v) a r]
      linarith [rank_node u b v]

theorem delete_bound (x : α) (t : STree α) :
    (Tdelete x t : ℝ) + potential (delete x t) - potential t ≤ 6 * rank t + 3 := by
  cases t with
  | leaf =>
    rw [Tdelete,Nat.cast_one]
    change (1:ℝ) + potential leaf - potential leaf ≤ 6 * rank leaf + 3
    rw [rank_leaf]; norm_num
  | node u b v =>
    have h := Asplay_bound x (node u b v)
    have he := rank_splay x (node u b v)
    rw [Asplay] at h
    rw [Tdelete,Nat.cast_add,Nat.cast_add,Nat.cast_one,delete]
    cases e : splay x (node u b v) with
    | leaf => have := (access_leaf _ _).mp e; contradiction
    | node l a r =>
      rw [e] at h he
      dsimp only
      split
      · linarith [join_bound l a r]
      · rw [Nat.cast_zero]
        linarith [rank_node u b v]

/-! ## 21.4. A worst-height insertion sequence -/

def chain : ℕ → STree ℕ
  | 0 => leaf
  | k+1 => node (chain k) k leaf

theorem ascending_chain (k : ℕ) :
    (List.range k).foldl (fun t x => insert x t) leaf = chain k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih]
    cases k with
    | zero => rfl
    | succ k =>
      have hs : splay (k+1) (node (chain k) k leaf) = node (chain k) k leaf := by
        rw [splay, access, seek.eq_def, go_gt.mpr (Nat.lt_succ_self k)]
        rfl
      rw [chain, List.foldl_cons, List.foldl_nil, insert, hs]
      simp [chain]

omit [LinearOrder α] in
theorem chain_height (k : ℕ) : height (chain k) = k := by
  induction k <;> simp [chain, height, *]

/-- Exercise 21.1. Ascending insertions attain height exactly k. -/
theorem ascending_height (k : ℕ) :
    height ((List.range k).foldl (fun t x => insert x t) leaf) = k := by
  rw [ascending_chain, chain_height]

end FunctionalAlgorithms.SplayTrees
