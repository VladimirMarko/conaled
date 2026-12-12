import SquareKit.Internal.Cubical.SmoothRawTree

/-! The presheaf of good trees over a displayed map, with its leaf,
indexed patch and inverse path. This constructs the underlying presheaf
before dependent filling or elimination. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite
universe u
variable {X Y Z : Siteᵒᵖ} {I J K : Cubeᵒᵖ}

namespace IndexedTree
variable {A W : Ordinary.{u}}

abbrev Value (W : Ordinary.{u}) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) := (W.obj X).obj I
def move (w : Value W X I) (f : X ⟶ Y) (k : I ⟶ J) : Value W Y J :=
  (W.obj Y).map k ((W.map f).app I w)

theorem move_move (w : Value W X I) (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ Z) (l : J ⟶ K) :
    move (move w f k) g l = move w (f ≫ g) (k ≫ l) := by
  unfold move
  rw [W.map_comp, NatTrans.comp_app, (W.obj Z).map_comp, types_comp_apply, types_comp_apply,
    NatTrans.naturality_apply]

theorem move_id (w : Value W X I) : move w (𝟙 X) (𝟙 I) = w := by
  unfold move
  rw [W.map_id, (W.obj X).map_id]
  rfl

structure Matching {S : Sieve X.unop} (p : PatchBranches (Raw A) S I) : Prop where
  natural : ∀ {J K : Cubeᵒᵖ} (k : I ⟶ J) (l : J ⟶ K)
    {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf : S f.unop) (c : Chain J Y Z) (hc : c.Valid),
    (p k f hf c hc).act (𝟙 Z) l = p (k ≫ l) f hf (c.subst l) (Chain.valid_subst l hc)
  omit_zero : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J)
    {Y Z U V : Siteᵒᵖ} (f : X ⟶ Y) (hf : S f.unop)
    {c : Chain J Y Z} {d : Chain J U V} (hc : c.Valid) (hd : d.Valid)
    {g : Y ⟶ U} {h : V ⟶ Z}, Chain.Omit c d g h →
    p k f hf c hc = (p k (f ≫ g) (S.downward_closed hf g.unop) d hd).act h (𝟙 J)

/-- A tree over w has all its leaves over restrictions of w. Matching
compares underlying trees, even across different composites of arrows. -/
inductive Good (π : A ⟶ W) : {X : Siteᵒᵖ} → {I : Cubeᵒᵖ} → Value W X I → Raw A X I → Prop where
  | leaf {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {w : Value W X I} {a : Value A X I}
      (e : (π.app X).app I a = w) : Good π w (.leaf a)
  | patch {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {w : Value W X I} {S : Sieve X.unop} {hs}
      {p : PatchBranches (Raw A) S I} (hp : Matching p)
      (children : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) {Y Z : Siteᵒᵖ} (f : X ⟶ Y) (hf)
        (c : Chain J Y Z) (hc), Good π (move w (f ≫ c.path) k) (p k f hf c hc)) :
      Good π w (.patch S hs p)
  | linv {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {w : Value W X I} {S : Sieve X.unop} {hs}
      {a : Raw A X I} {r h0 h1} (ha : Good π w a) : Good π w (.linv S hs a r h0 h1)
  | hcomp {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {w : Value W X I} {φ : Face.Carrier I.unop.dimension}
      {h} {a : Raw A X I} {t : TubeBranches (Raw A) X (I := I) φ}
      (ha : Good π w a) (ht : Raw.Compatible t)
      (bottom : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) (hk) {Y : Siteᵒᵖ} (f : X ⟶ Y),
        t k hk f (Cube.endpoint _ false) = a.act f k)
      (children : ∀ {J : Cubeᵒᵖ} (k : I ⟶ J) (hk) {Y : Siteᵒᵖ} (f : X ⟶ Y) (r),
        Good π (move w f k) (t k hk f r)) :
      Good π w (.hcomp φ h a t)

variable {π : A ⟶ W} {w : Value W X I} {a : Raw A X I}

theorem Good.composes (ha : Good π w a) : a.Composes := by
  induction ha with
  | leaf => exact Raw.comp_leaf _
  | patch => exact Raw.comp_patch _
  | linv _ ih => exact Raw.comp_linv ih
  | hcomp _ ht _ _ ih _ => exact Raw.comp_hcomp ih ht

theorem Matching.restrict {S : Sieve X.unop} {p : PatchBranches (Raw A) S I}
    (hp : Matching p) (f : X ⟶ Y) (k : I ⟶ J) :
    Matching (S := S.pullback f.unop) (I := J)
      (fun {_} l {_ _} g hg c hc => p (k ≫ l) (f ≫ g) hg c hc) where
  natural {_ _} l m {_ _} g hg c hc := by
    simpa only [Category.assoc] using hp.natural (k ≫ l) m (f ≫ g) hg c hc
  omit_zero {_} l {_ _ _ _} g hg {_ _} hc hd {_ _} e := by
    simpa only [Category.assoc] using hp.omit_zero (k ≫ l) (f ≫ g) hg hc hd e

theorem Good.act (ha : Good π w a) (f : X ⟶ Y) (k : I ⟶ J) :
    Good π (move w f k) (a.act f k) := by
  induction ha generalizing Y J with
  | @leaf X I w a e =>
    apply Good.leaf
    rw [NatTrans.naturality_apply (π.app Y) k, ← e]
    unfold move
    exact congrArg ((W.obj Y).map k) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (π.naturality f) I) a)
  | @patch X I w S hs p hp children _ =>
    apply Good.patch (hp.restrict f k)
    intro K l U V g hg c hc
    rw [move_move, ← Category.assoc f]
    exact children _ _ _ _ _
  | @linv X I w S hs a r h0 h1 ha ih =>
    by_cases e : Cube.comp k.unop r = Cube.endpoint _ false
    · rw [Raw.linv_zero a f k e]
      apply Good.patch
      · constructor
        · intros
          simp only [ha.composes _ _ _ _, Category.comp_id, Chain.path_subst, Category.assoc]
        · intro K l U V U' V' g hg c d hc hd i j del
          simp only [ha.composes _ _ _ _, Category.comp_id, del.path_eq, Category.assoc]
      · intros
        rw [move_move]
        exact ih _ _
    by_cases e' : Cube.comp k.unop r = Cube.endpoint _ true
    · rw [Raw.linv_one a f k e']
      exact ih f k
    rw [Raw.linv_inner a f k e e']
    exact .linv (ih f k)
  | @hcomp X I w φ h a t ha ht bottom children ih _ =>
    by_cases e : Face.Full (Face.substitute k.unop φ)
    · rw [Raw.comp_full a t f k e]
      exact children _ _ _ _
    rw [Raw.comp_partial a t f k e]
    apply Good.hcomp (ih f k)
    · intro U V K L g l hl r i m hm
      have hx : Face.Full (Face.substitute ((k ≫ l) ≫ m).unop φ) := by
        rw [Category.assoc]
        rw [Face.substitute_comp] at hm
        exact hm
      simpa only [Category.assoc] using ht (f ≫ g) (k ≫ l) (by rw [Face.substitute_comp] at hl; exact hl) r i m hx
    · intros
      rw [bottom, ha.composes]
    · intros
      rw [move_move]
      exact children _ _ _ _

/-- Even a patch without leaves retains its base. -/
@[ext] structure Total (π : A ⟶ W) (X : Siteᵒᵖ) (I : Cubeᵒᵖ) where
  base : Value W X I
  tree : Raw A X I
  good : Good π base tree

def Total.restrict (t : Total π X I) (f : X ⟶ Y) (k : I ⟶ J) : Total π Y J :=
  ⟨move t.base f k, t.tree.act f k, t.good.act f k⟩

theorem Total.restrict_id (t : Total π X I) : t.restrict (𝟙 X) (𝟙 I) = t :=
  Total.ext (move_id t.base) (Raw.act_id t.tree)

theorem Total.restrict_comp (t : Total π X I) (f : X ⟶ Y) (k : I ⟶ J) (g : Y ⟶ Z) (l : J ⟶ K) :
    (t.restrict f k).restrict g l = t.restrict (f ≫ g) (k ≫ l) :=
  Total.ext (move_move _ _ _ _ _) (t.good.composes _ _ _ _)

def stage (π : A ⟶ W) (X : Siteᵒᵖ) : Presheaf.Context.{u} where
  obj I := Total π X I
  map k := TypeCat.ofHom fun t => t.restrict (𝟙 X) k
  map_id I := ConcreteCategory.hom_ext _ _ Total.restrict_id
  map_comp k l := by
    apply ConcreteCategory.hom_ext
    intro t
    have h := (t.restrict_comp (𝟙 X) k (𝟙 X) l).symm
    rw [Category.id_comp] at h
    exact h

def trees (π : A ⟶ W) : Ordinary.{u} where
  obj := stage π
  map {X Y} f := {
    app I := TypeCat.ofHom fun t => t.restrict f (𝟙 I)
    naturality I J k := by
      apply ConcreteCategory.hom_ext
      intro t
      change (t.restrict (𝟙 X) k).restrict f (𝟙 J) = (t.restrict f (𝟙 I)).restrict (𝟙 Y) k
      have h := t.restrict_comp (𝟙 X) k f (𝟙 J)
      have q := t.restrict_comp f (𝟙 I) (𝟙 Y) k
      rw [Category.id_comp, Category.comp_id] at h q
      exact h.trans q.symm }
  map_id X := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro t
    exact Total.restrict_id t
  map_comp f g := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro t
    have h := (t.restrict_comp f (𝟙 I) g (𝟙 I)).symm
    rw [Category.id_comp] at h
    exact h

def baseMap (π : A ⟶ W) : trees π ⟶ W where
  app X := {
    app I := TypeCat.ofHom Total.base
    naturality I J k := by
      apply ConcreteCategory.hom_ext
      intro t
      change move t.base (𝟙 X) k = _
      unfold move
      rw [W.map_id]
      rfl }
  naturality X Y f := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro t
    change move t.base f (𝟙 I) = _
    unfold move
    rw [(W.obj Y).map_id]
    rfl

def includeLeaf (π : A ⟶ W) : A ⟶ trees π where
  app X := {
    app I := TypeCat.ofHom fun a => ⟨(π.app X).app I a, .leaf a, .leaf rfl⟩
    naturality I J k := by
      apply ConcreteCategory.hom_ext
      intro a
      apply Total.ext
      · change (π.app X).app J ((A.obj X).map k a) = move _ (𝟙 X) k
        unfold move
        rw [W.map_id]
        exact NatTrans.naturality_apply (π.app X) k a
      · change Raw.leaf _ = Raw.leaf ((A.obj X).map k ((A.map (𝟙 X)).app I a))
        rw [A.map_id]
        rfl }
  naturality X Y f := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro a
    apply Total.ext
    · change (π.app Y).app I ((A.map f).app I a) = move _ f (𝟙 I)
      unfold move
      rw [(W.obj Y).map_id]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (π.naturality f) I) a
    · change Raw.leaf _ = Raw.leaf ((A.obj Y).map (𝟙 I) ((A.map f).app I a))
      rw [(A.obj Y).map_id]
      rfl

theorem leaf_over (π : A ⟶ W) : includeLeaf π ≫ baseMap π = π := rfl

variable {S : Sieve X.unop}

def branches (d : Descent (trees π) S I) : PatchBranches (Raw A) S I :=
  fun {_} k {_ _} f hf c hc => (d.get k f hf c hc).tree

theorem matching (d : Descent (trees π) S I) : Matching (branches d) where
  natural {_ _} k l {_ _} f hf c hc := congrArg Total.tree (d.natural k l f hf c hc)
  omit_zero {_} k {_ _ _ _} f hf {_ _} hc hd {_ _} del :=
    congrArg Total.tree (d.omit_zero k f hf hc hd del)

/-- Consume actual descent data over the canonical datum of w. -/
def patch (hs : S ∈ SmoothOpenSite.topology X.unop) (w : Value W X I)
    (d : Descent (trees π) S I)
    (hd : Descent.map (baseMap π) d = Descent.unit S w) : Total π X I where
  base := w
  tree := .patch S hs (branches d)
  good := by
    apply Good.patch (matching d)
    intro J k Y Z f hf c hc
    have e : (d.get k f hf c hc).base = move w (f ≫ c.path) k :=
      congrArg (fun q => q.get k f hf c hc) hd
    rw [← e]
    exact (d.get k f hf c hc).good

theorem unit_base (S : Sieve X.unop) (t : Total π X I) :
    Descent.map (baseMap π) (Descent.unit S t) = Descent.unit S t.base := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Descent.eta_post S (baseMap π)) I) t

def reassemble (S : Sieve X.unop) (hs : S ∈ SmoothOpenSite.topology X.unop)
    (t : Total π X I) : Total π X I :=
  patch hs t.base (Descent.unit S t) (unit_base S t)

theorem reassemble_branch (S : Sieve X.unop) (t : Total π X I)
    (k : I ⟶ J) (f : X ⟶ Y) (hf : S f.unop) (c : Chain J Y Z) (hc : c.Valid) :
    branches (Descent.unit (A := trees π) S t) k f hf c hc = t.tree.act (f ≫ c.path) k := by
  have h := t.good.composes (f ≫ c.path) (𝟙 I) (𝟙 Z) k
  rw [Category.id_comp, Category.comp_id] at h
  exact h

theorem patch_restrict {hs : S ∈ SmoothOpenSite.topology X.unop}
    (d : Descent (trees π) S I) (hd : Descent.map (baseMap π) d = Descent.unit S w)
    (f : X ⟶ Y) (k : I ⟶ J) :
    let d' := ((Descent.restrict (trees π) S f).app I d).cube k
    ∃ hd', (patch hs w d hd).restrict f k =
      patch (SmoothOpenSite.topology.pullback_stable f.unop hs) (move w f k) d' hd' := by
  intro d'
  have hd' : Descent.map (baseMap π) d' = Descent.unit (S.pullback f.unop) (move w f k) := by
    apply Descent.ext
    funext K l U V g hg c hc
    have e : (d.get (k ≫ l) (f ≫ g) hg c hc).base = move w ((f ≫ g) ≫ c.path) (k ≫ l) :=
      congrArg (fun q => q.get (k ≫ l) (f ≫ g) hg c hc) hd
    change (d.get (k ≫ l) (f ≫ g) hg c hc).base = move (move w f k) (g ≫ c.path) l
    rw [e, move_move, Category.assoc]
  exact ⟨hd', rfl⟩

theorem reassemble_restrict (hs : S ∈ SmoothOpenSite.topology X.unop)
    (t : Total π X I) (f : X ⟶ Y) (k : I ⟶ J) :
    (reassemble S hs t).restrict f k =
      reassemble _ (SmoothOpenSite.topology.pullback_stable f.unop hs) (t.restrict f k) := by
  refine Total.ext rfl ?_
  refine Raw.patch_ext rfl ?_
  intro K l U V g hg hg' c hc
  change branches (Descent.unit (A := trees π) S t) (k ≫ l) (f ≫ g) hg c hc =
    branches (Descent.unit (A := trees π) (S.pullback f.unop) (t.restrict f k)) l g hg' c hc
  refine (reassemble_branch S t (k ≫ l) (f ≫ g) hg c hc).trans ?_
  rw [reassemble_branch]
  exact (congrArg (fun m => t.tree.act m (k ≫ l)) (Category.assoc f g c.path)).trans
    (t.good.composes f k (g ≫ c.path) l).symm

open Classical

/-- From patch of the descent unit at zero to the original tree at one. -/
def inverse (S : Sieve X.unop) (hs : S ∈ SmoothOpenSite.topology X.unop)
    (t : Total π X I) (r : Chain.Weight I) : Total π X I :=
  if h0 : r = Cube.endpoint _ false then reassemble S hs t
  else if h1 : r = Cube.endpoint _ true then t
  else ⟨t.base, .linv S hs t.tree r h0 h1, .linv t.good⟩

theorem inverse_zero (hs : S ∈ SmoothOpenSite.topology X.unop) (t : Total π X I) :
    inverse S hs t (Cube.endpoint _ false) = reassemble S hs t := by simp [inverse]

theorem inverse_one (hs : S ∈ SmoothOpenSite.topology X.unop) (t : Total π X I) :
    inverse S hs t (Cube.endpoint _ true) = t := by
  simp [inverse, Raw.endpoint_ne]

theorem inverse_over (hs : S ∈ SmoothOpenSite.topology X.unop) (t : Total π X I)
    (r : Chain.Weight I) : (inverse S hs t r).base = t.base := by
  unfold inverse
  split_ifs <;> rfl

theorem inverse_restrict (hs : S ∈ SmoothOpenSite.topology X.unop) (t : Total π X I)
    (r : Chain.Weight I) (f : X ⟶ Y) (k : I ⟶ J) :
    (inverse S hs t r).restrict f k =
      inverse _ (SmoothOpenSite.topology.pullback_stable f.unop hs)
        (t.restrict f k) (Cube.comp k.unop r) := by
  by_cases h0 : r = Cube.endpoint _ false
  · rw [h0, inverse_zero, Cube.comp_endpoint, inverse_zero, reassemble_restrict]
  by_cases h1 : r = Cube.endpoint _ true
  · rw [h1, inverse_one, Cube.comp_endpoint, inverse_one]
  apply Total.ext
  · change move (inverse S hs t r).base f k = _
    rw [inverse_over, inverse_over]
    rfl
  simp only [inverse, h0, h1, ↓reduceDIte, Total.restrict]
  split
  · rename_i e
    rw [Raw.linv_zero _ f k e]
    refine Raw.patch_ext rfl ?_
    intro K l U V g hg hg' c hc
    exact (t.good.composes f k (g ≫ c.path) l).symm.trans
      (reassemble_branch _ (t.restrict f k) l g hg' c hc).symm
  · split
    · exact Raw.linv_one _ _ _ (by assumption)
    · exact Raw.linv_inner _ _ _ (by assumption) (by assumption)

end IndexedTree
end SquareKit.Cubical.SmoothModes
