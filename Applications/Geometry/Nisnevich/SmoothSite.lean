import Applications.Geometry.SmoothSite
import Applications.Geometry.Nisnevich.Topology
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.CategoryTheory.Limits.Over
/-! Nisnevich covers on the full smooth finite-presentation site. Only pullbacks of
étale covering arrows are constructed; all morphisms over the base are retained. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
universe u w
variable {S : Scheme.{u}}
abbrev forget (S : Scheme.{u}) : Motivic.SmoothSite S ⥤ Scheme.{u} :=
  MorphismProperty.Over.forget Motivic.smoothFP ⊤ S ⋙ CategoryTheory.Over.forget S
instance {X Y : Motivic.SmoothSite S} (f : X ⟶ Y) : QuasiCompact f.left := by
  have : QuasiCompact (f.left ≫ Y.hom) := by rw [CategoryTheory.Over.w]; infer_instance
  exact QuasiCompact.of_comp f.left Y.hom
instance {X Y : Motivic.SmoothSite S} (f : X ⟶ Y) : QuasiSeparated f.left := by
  have : QuasiSeparated (f.left ≫ Y.hom) := by rw [CategoryTheory.Over.w]; infer_instance
  exact QuasiSeparated.of_comp f.left Y.hom
section CoverPullback
variable {X Y Z : Motivic.SmoothSite S} (f : Y ⟶ X) (g : Z ⟶ X) [Etale f.left]
def coverPullback : Motivic.SmoothSite S :=
  Motivic.SmoothSite.mk (pullback.fst g.left f.left ≫ Z.hom)
def fst : coverPullback f g ⟶ Z := MorphismProperty.Over.homMk (pullback.fst _ _) rfl
def snd : coverPullback f g ⟶ Y := MorphismProperty.Over.homMk (pullback.snd _ _) (by
  change pullback.snd g.left f.left ≫ Y.hom = pullback.fst g.left f.left ≫ Z.hom
  calc
    _ = pullback.snd g.left f.left ≫ f.left ≫ X.hom := by rw [MorphismProperty.Over.w]
    _ = pullback.fst g.left f.left ≫ g.left ≫ X.hom := by rw [pullback.condition_assoc]
    _ = _ := by rw [MorphismProperty.Over.w])
lemma square : IsPullback (fst f g) (snd f g) g f := by
  apply IsPullback.of_map_of_faithful (forget S)
  exact IsPullback.of_hasPullback g.left f.left
instance : HasPullback g f := (square f g).hasPullback
instance : PreservesLimit (cospan g f) (forget S) := by
  apply preservesLimit_of_preserves_limit_cone (square f g).isLimit
  exact ((square f g).cone.isLimitMapConeEquiv (forget S)).symm
    (IsPullback.of_hasPullback g.left f.left).isLimit
end CoverPullback

/-- Covers on the unchanged full smooth finite-presentation category. -/
def precoverage (S : Scheme.{u}) : Precoverage (Motivic.SmoothSite S) :=
  AlgebraicGeometry.Nisnevich.precoverage.comap (forget S)

instance (S : Scheme.{u}) : (precoverage S).HasIsos :=
  inferInstanceAs (AlgebraicGeometry.Nisnevich.precoverage.comap (forget S)).HasIsos
instance (S : Scheme.{u}) : (precoverage S).IsStableUnderComposition :=
  inferInstanceAs (AlgebraicGeometry.Nisnevich.precoverage.comap (forget S)).IsStableUnderComposition
instance (S : Scheme.{u}) : Precoverage.Small.{u} (precoverage S) :=
  inferInstanceAs (Precoverage.Small.{u} (AlgebraicGeometry.Nisnevich.precoverage.comap (forget S)))

lemma family_iff {X : Motivic.SmoothSite S} {ι : Type*} (U : ι → Motivic.SmoothSite S)
    (f : ∀ i, U i ⟶ X) :
    Presieve.ofArrows U f ∈ precoverage S X ↔
      AlgebraicGeometry.Nisnevich.CompletelyDecomposed (fun i ↦ (U i).left) (fun i ↦ (f i).left) ∧
        ∀ i, Etale (f i).left := by
  change (Presieve.ofArrows U f).map (forget S) ∈ AlgebraicGeometry.Nisnevich.precoverage X.left ↔ _
  rw [Presieve.map_ofArrows]
  exact AlgebraicGeometry.Nisnevich.family_iff _ _

instance (S : Scheme.{u}) : (precoverage S).HasPullbacks where
  hasPullbacks_of_mem {X Y} R g hR := by
    constructor
    intro Z f hf
    have : Etale f.left := hR.2 (R.map_map hf)
    exact (square f g).flip.hasPullback

instance (S : Scheme.{u}) : (precoverage S).IsStableUnderBaseChange where
  mem_coverings_of_isPullback {ι} X U f hf Y g P p₁ p₂ hp := by
    have he := (family_iff U f).mp hf
    let (i : ι) : Etale (f i).left := he.2 i
    change (Presieve.ofArrows P p₁).map (forget S) ∈ AlgebraicGeometry.Nisnevich.precoverage Y.left
    rw [Presieve.map_ofArrows]
    apply Precoverage.mem_coverings_of_isPullback (fun i ↦ (f i).left)
      ((AlgebraicGeometry.Nisnevich.family_iff _ _).mpr he) g.left
      (fun i ↦ (p₁ i).left) (fun i ↦ (p₂ i).left)
    intro i
    exact (hp i).map (forget S)

abbrev coverage (S : Scheme.{u}) : Coverage (Motivic.SmoothSite S) := (precoverage S).toCoverage
abbrev topology (S : Scheme.{u}) : GrothendieckTopology (Motivic.SmoothSite S) := (precoverage S).toGrothendieck

/-- Empty families cover exactly the empty underlying schemes. -/
lemma empty_cover_iff {S : Scheme.{u}} {X : Motivic.SmoothSite S} {ι : Type w}
    [IsEmpty ι] (U : ι → Motivic.SmoothSite S) (f : ∀ i, U i ⟶ X) :
    Presieve.ofArrows U f ∈ precoverage S X ↔ IsEmpty X.left := by
  rw [family_iff, AlgebraicGeometry.Nisnevich.empty_iff]
  simp only [IsEmpty.forall_iff, and_true]
end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
