import SquareKit.Internal.Cubical.SmoothTreeFold
import SquareKit.Internal.Cubical.SmoothTubeComposition
import SquareKit.Internal.Cubical.SmoothPointComposition
import SquareKit.Internal.Cubical.SmoothTreeChange

/-! Extend branches on points and retract the leaf inclusion over its original base. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree Presheaf Limits
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A W M : Ordinary.{u}}

namespace Points
variable {B C : Context.{u}} {p : B ⟶ C}
set_option backward.isDefEq.respectTransparency false

theorem patch_over {S : Sieve X.unop} (hs : S ∈ SmoothOpenSite.topology X.unop)
    (w : Value (space C) X I) (d : Descent (space B) S I)
    (hd : PatchOver (Projection.ofMap (arrow p)) w d) :
    atLabel (arrow p) ((Descent.patch S hs B).app I d) = w := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (Descent.patch_post S hs p) I) d
  change (Descent.patch S hs C).app I (Descent.map (arrow p) d) = _ at h
  rw [hd.map] at h
  exact h.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (Descent.eta_patch S hs C) I) w)

theorem patch_move {S : Sieve X.unop} (hs : S ∈ SmoothOpenSite.topology X.unop)
    (d : Descent (space B) S I) (f : X ⟶ Y) (k : I ⟶ J) :
    move (W := space B) ((Descent.patch S hs B).app I d) f k =
      (Descent.patch _ (SmoothOpenSite.topology.pullback_stable f.unop hs) B).app J
        (((Descent.restrict (space B) S f).app I d).cube k) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (Descent.patch_restrict S hs B f) I) d
  refine (congrArg ((space B).obj Y |>.map k) h).trans ?_
  exact (NatTrans.naturality_apply (Descent.patch _ (SmoothOpenSite.topology.pullback_stable f.unop hs) B)
    k ((Descent.restrict (space B) S f).app I d)).symm

def patching (p : B ⟶ C) : Patching (Projection.ofMap (arrow p)) where
  patch {X I S} hs _ d _ := (Descent.patch S hs B).app I d
  patch_over hs w d hd := patch_over hs w d hd
  patch_move hs _ d _ f k := patch_move hs d f k
  inverse _ _ m _ := m
  inverse_over _ _ _ _ := rfl
  zero {X I} S hs m := by
    symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Descent.eta_patch S hs B) I) m
  one _ _ _ := rfl
  inverse_move _ _ _ _ _ _ := rfl

variable (π : A ⟶ W) (a : A.obj here ⟶ B) (v : W.obj here ⟶ C)
  (ha : a ≫ p = π.app here ≫ v) {F : HomogeneousOp (arrow p)} (hF : F.Lawful)

theorem assemble_post (a : A.obj here ⟶ B) (p : B ⟶ C) :
    assemble a ≫ arrow p = assemble (a ≫ p) :=
  (pointMode.adjunction.homEquiv_naturality_right a p).symm

theorem assemble_pre (π : A ⟶ W) (v : W.obj here ⟶ C) :
    π ≫ assemble v = assemble (π.app here ≫ v) :=
  (pointMode.adjunction.homEquiv_naturality_left π v).symm

theorem assemble_square (ha : a ≫ p = π.app here ≫ v) :
    assemble a ≫ arrow p = π ≫ assemble v := by rw [assemble_pre, assemble_post, ha]

def extend (ha : a ≫ p = π.app here ≫ v) (hF : F.Lawful) : trees π ⟶ space B :=
  mapTrees (assemble_square π a v ha) ≫
    (algebraOfPatch (patching p) (𝟙 (space B)) (Category.id_comp (arrow p))
      hF).foldMap

theorem extend_leaf (ha : a ≫ p = π.app here ≫ v) (hF : F.Lawful) :
    includeLeaf π ≫ extend π a v ha hF = assemble a := by
  unfold extend
  rw [← Category.assoc, mapTrees_leaf, Category.assoc]
  rfl

theorem extend_over (ha : a ≫ p = π.app here ≫ v) (hF : F.Lawful) :
    extend π a v ha hF ≫ arrow p = baseMap π ≫ assemble v := by
  unfold extend
  rw [Category.assoc, Algebra.foldMap_over, mapTrees_base]

def onPoints (ha : a ≫ p = π.app here ≫ v) (hF : F.Lawful) : (trees π).obj here ⟶ B :=
  (pointMode.adjunction.homEquiv _ _).symm (extend π a v ha hF)

theorem assemble_onPoints (ha : a ≫ p = π.app here ≫ v) (hF : F.Lawful) :
    assemble (onPoints π a v ha hF) = extend π a v ha hF :=
  (pointMode.adjunction.homEquiv _ _).apply_symm_apply _

theorem onPoints_leaf (ha : a ≫ p = π.app here ≫ v) (hF : F.Lawful) :
    (includeLeaf π).app here ≫ onPoints π a v ha hF = a := by
  apply (pointMode.adjunction.homEquiv A B).injective
  change assemble _ = assemble _
  rw [← assemble_pre, assemble_onPoints, extend_leaf]

theorem onPoints_over (ha : a ≫ p = π.app here ≫ v) (hF : F.Lawful) :
    onPoints π a v ha hF ≫ p = (baseMap π).app here ≫ v := by
  apply (pointMode.adjunction.homEquiv (trees π) C).injective
  change assemble _ = assemble _
  rw [← assemble_post, ← assemble_pre, assemble_onPoints, extend_over]

/-- Precompose the whole input square. No change of the selected
target composition is involved. -/
theorem onPoints_pre {A' W' : Ordinary.{u}} {π' : A' ⟶ W'} {α : A' ⟶ A} {σ : W' ⟶ W}
    (e : α ≫ π = π' ≫ σ) (ha : a ≫ p = π.app here ≫ v) (hF : F.Lawful) :
    (mapTrees e).app here ≫ onPoints π a v ha hF =
      onPoints π' (α.app here ≫ a) (σ.app here ≫ v) (by
        rw [Category.assoc, ha, ← Category.assoc, ← NatTrans.comp_app,
          e, NatTrans.comp_app, Category.assoc]) hF := by
  apply (pointMode.adjunction.homEquiv (trees π') B).injective
  change assemble _ = assemble _
  rw [← assemble_pre, assemble_onPoints, assemble_onPoints]
  unfold extend
  rw [← Category.assoc, ← mapTrees_comp]
  congr 2
  · exact assemble_pre σ v
  · exact assemble_pre α a

abbrev V (p : B ⟶ C) := (trees (StageFilling.delta p)).obj here
abbrev j (p : B ⟶ C) : B ⟶ V p := (includeLeaf (StageFilling.delta p)).app here

variable (G : Composition (StageFilling.delta p)) (hG : G.Lawful)

def retract (hG : G.Lawful) : V p ⟶ B :=
  onPoints (StageFilling.delta p) (𝟙 B) (𝟙 C) (p := p)
    ((Category.id_comp p).trans (Category.comp_id p).symm) (Composition.homogeneous_lawful (compose_lawful G hG))

theorem j_retract (hG : G.Lawful) : j p ≫ retract G hG = 𝟙 B :=
  onPoints_leaf (StageFilling.delta p) (𝟙 B) (𝟙 C) _ (Composition.homogeneous_lawful (compose_lawful G hG))

theorem retract_over (hG : G.Lawful) :
    retract G hG ≫ p = (baseMap (StageFilling.delta p)).app here :=
  (onPoints_over (StageFilling.delta p) (𝟙 B) (𝟙 C) _ (Composition.homogeneous_lawful (compose_lawful G hG))).trans
    (Category.comp_id _)

theorem j_mono (p : B ⟶ C) : Mono (j p) where
  right_cancellation g h e := by
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app e I) x
    exact Raw.leaf.inj (congrArg (Total.tree (π := StageFilling.delta p) (X := here) (I := I)) he)

end Points
end SquareKit.Cubical.SmoothModes
