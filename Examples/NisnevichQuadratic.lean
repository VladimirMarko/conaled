import Applications.Geometry.Nisnevich.Quadratic
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Motivic
open AlgebraicGeometry.Nisnevich.Quadratic
namespace Examples.NisnevichQuadratic
universe u w

def realToRational : Spec (.of ℝ) ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ))
def complexToReal : Spec (.of ℂ) ⟶ Spec (.of ℝ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))

example : Presieve.ofArrows siteMembers siteArrows ∈
    SmoothSite.Nisnevich.precoverage _ target := siteCover

/-- The quadratic cover survives the actual two-stage Q to R to C pullback. -/
lemma complex_cover : Presieve.ofArrows
    (fun i ↦ (SmoothSite.baseChange complexToReal).obj
      ((SmoothSite.baseChange realToRational).obj (siteMembers i)))
    (fun i ↦ (SmoothSite.baseChange complexToReal).map
      ((SmoothSite.baseChange realToRational).map (siteArrows i))) ∈
    SmoothSite.Nisnevich.precoverage _ ((SmoothSite.baseChange complexToReal).obj
      ((SmoothSite.baseChange realToRational).obj target)) :=
  SmoothSite.Nisnevich.baseChange_cover complexToReal _ _
    (SmoothSite.Nisnevich.baseChange_cover realToRational _ _ siteCover)

/-- The native comparison recovers the one-step complex cover. -/
lemma complex_cover_direct : Presieve.ofArrows
    (fun i ↦ (SmoothSite.baseChange (complexToReal ≫ realToRational)).obj (siteMembers i))
    (fun i ↦ (SmoothSite.baseChange (complexToReal ≫ realToRational)).map (siteArrows i)) ∈
    SmoothSite.Nisnevich.precoverage _
      ((SmoothSite.baseChange (complexToReal ≫ realToRational)).obj target) :=
  (SmoothSite.Nisnevich.baseChangeComp_cover realToRational complexToReal _ _).mpr complex_cover

example (W : line.Opens) (hW : Nonempty W) (s : W.toScheme ⟶ V) :
    s ≫ leg ≠ W.ι := no_open_section W hW s
example : ¬ IsOpenImmersion leg := not_openImmersion
example (x : line) (hx : x ∉ punctured) :
    ∃ y : V, leg y = x ∧ IsIso (leg.residueFieldMap y) := split_on_complement x hx

/-- Coherence is checked on each covering arrow's source, with arbitrary base maps. -/
example {S T R B : Scheme.{u}} (f : T ⟶ S) (g : R ⟶ T) (h : B ⟶ R)
    {ι : Type w} (U : ι → SmoothSite S) (i : ι) :
    (SmoothSite.baseChangeComp (g ≫ f) h).hom.app (U i) ≫
      (SmoothSite.baseChange h).map ((SmoothSite.baseChangeComp f g).hom.app (U i)) =
    (SmoothSite.baseChangeCongr (Category.assoc h g f).symm).hom.app (U i) ≫
      (SmoothSite.baseChangeComp f (h ≫ g)).hom.app (U i) ≫
        (SmoothSite.baseChangeComp g h).hom.app ((SmoothSite.baseChange f).obj (U i)) :=
  SmoothSite.baseChange_triple f g h (U i)

example {S T : Scheme.{u}} (f : T ⟶ S) (X : SmoothSite S) :
    (SmoothSite.baseChangeComp f (𝟙 T)).hom.app X ≫
      (SmoothSite.baseChangeId T).hom.app ((SmoothSite.baseChange f).obj X) =
    (SmoothSite.baseChangeCongr (Category.id_comp f)).hom.app X :=
  SmoothSite.baseChange_unit_left f X

example {S T : Scheme.{u}} (f : T ⟶ S) (X : SmoothSite S) :
    (SmoothSite.baseChangeComp (𝟙 S) f).hom.app X ≫
      (SmoothSite.baseChange f).map ((SmoothSite.baseChangeId S).hom.app X) =
    (SmoothSite.baseChangeCongr (Category.comp_id f)).hom.app X :=
  SmoothSite.baseChange_unit_right f X

/-- Pull the non-Zariski quadratic family to a base with two rational components. -/
def doubledBase : Scheme := Spec (.of ℚ) ⨿ Spec (.of ℚ)
def foldBase : doubledBase ⟶ Spec (.of ℚ) := coprod.desc (𝟙 _) (𝟙 _)

lemma disconnected_cover : Presieve.ofArrows
    (fun i ↦ (SmoothSite.baseChange foldBase).obj (siteMembers i))
    (fun i ↦ (SmoothSite.baseChange foldBase).map (siteArrows i)) ∈
    SmoothSite.Nisnevich.precoverage doubledBase
      ((SmoothSite.baseChange foldBase).obj target) :=
  SmoothSite.Nisnevich.baseChange_cover foldBase _ _ siteCover

/-- Restricting the disconnected-base cover to either component again gives a cover. -/
lemma component_cover (j : Spec (.of ℚ) ⟶ doubledBase) : Presieve.ofArrows
    (fun i ↦ (SmoothSite.baseChange j).obj ((SmoothSite.baseChange foldBase).obj (siteMembers i)))
    (fun i ↦ (SmoothSite.baseChange j).map ((SmoothSite.baseChange foldBase).map (siteArrows i))) ∈
    SmoothSite.Nisnevich.precoverage _
      ((SmoothSite.baseChange j).obj ((SmoothSite.baseChange foldBase).obj target)) :=
  SmoothSite.Nisnevich.baseChange_cover j _ _ disconnected_cover

example : (coprod.inl : Spec (.of ℚ) ⟶ doubledBase) ≫ foldBase = 𝟙 _ := by
  simp [foldBase]
example : (coprod.inr : Spec (.of ℚ) ⟶ doubledBase) ≫ foldBase = 𝟙 _ := by
  simp [foldBase]

example (W : line.Opens) (hW : onePoint (⊥ : PrimeSpectrum ℚ) ∈ W)
    (s : W.toScheme ⟶ V) : s ≫ leg ≠ W.ι :=
  no_open_section W ⟨⟨_, hW⟩⟩ s

example : IsClosedImmersion onePoint := inferInstance
example : IsReduced (Spec (.of ℚ)) := inferInstance
end Examples.NisnevichQuadratic
