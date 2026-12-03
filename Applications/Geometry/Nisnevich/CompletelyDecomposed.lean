import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Morphisms.Etale
/-! Completely decomposed families: splitting of the actual residue map is
 equivalent to lifting every field-valued point, without an étaleness premise. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace AlgebraicGeometry.Nisnevich
universe u w
variable {X Y : Scheme.{u}}
/-- A lift of the canonical residue point splits the actual induced residue map. -/
lemma split_of_residue_lift (f : Y ⟶ X) (x : X)
    (b : Spec (X.residueField x) ⟶ Y) (h : b ≫ f = X.fromSpecResidueField x) :
    ∃ y, f y = x ∧ IsIso (f.residueFieldMap y) := by
  obtain ⟨⟨y, r⟩, rfl⟩ := (Scheme.SpecToEquivOfField (X.residueField x) Y).symm.surjective b
  have he : (Scheme.SpecToEquivOfField (X.residueField x) X).symm
      ⟨f y, f.residueFieldMap y ≫ r⟩ =
      (Scheme.SpecToEquivOfField (X.residueField x) X).symm ⟨x, 𝟙 _⟩ := by
    change Spec.map (f.residueFieldMap y ≫ r) ≫ X.fromSpecResidueField (f y) =
      Spec.map (𝟙 (X.residueField x)) ≫ X.fromSpecResidueField x
    rw [Spec.map_comp, Category.assoc, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Spec.map_id, Category.id_comp]
    exact h
  obtain ⟨hy, hr⟩ := Scheme.SpecToEquivOfField_eq_iff.mp
    ((Scheme.SpecToEquivOfField (X.residueField x) X).symm.injective he)
  refine ⟨y, hy, ?_⟩
  dsimp only at hy hr
  subst x
  simp only [Scheme.residueFieldCongr_refl, Iso.refl_hom, Category.comp_id] at hr
  have hb : Function.Bijective (f.residueFieldMap y).hom := by
    refine ⟨(f.residueFieldMap y).hom.injective, fun z ↦ ⟨r z, ?_⟩⟩
    apply r.hom.injective
    exact ConcreteCategory.congr_hom hr (r z)
  exact (ConcreteCategory.isIso_iff_bijective _).mpr hb

/-- Every point lifts with invertible induced residue-field map. -/
def CompletelyDecomposed {ι : Type w} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) : Prop :=
  ∀ x, ∃ i y, f i y = x ∧ IsIso ((f i).residueFieldMap y)
/-- Every field-valued point lifts through some member; the member may depend on the point. -/
def FieldLifting {ι : Type w} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) : Prop :=
  ∀ (K : Type u) [Field K], ∀ (a : Spec (.of K) ⟶ X), ∃ i, ∃ (b : Spec (.of K) ⟶ U i), b ≫ f i = a
lemma completelyDecomposed_iff_fieldLifting {ι : Type w} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) :
    CompletelyDecomposed U f ↔ FieldLifting U f := by
  constructor
  · intro h K _ a
    obtain ⟨⟨x, r⟩, rfl⟩ := (Scheme.SpecToEquivOfField K X).symm.surjective a
    obtain ⟨i, y, rfl, hi⟩ := h x
    let := hi
    refine ⟨i, Spec.map (inv ((f i).residueFieldMap y) ≫ r) ≫ (U i).fromSpecResidueField y, ?_⟩
    simp [Scheme.SpecToEquivOfField, Spec.map_comp, Category.assoc,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  · intro h x
    obtain ⟨i, b, hb⟩ := h (X.residueField x) (X.fromSpecResidueField x)
    obtain ⟨y, hy, hi⟩ := split_of_residue_lift (f i) x b hb
    exact ⟨i, y, hy, hi⟩
/-- One member for each point gives a cover indexed in the scheme universe. -/
lemma exists_small_refinement {ι : Type w} {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ X}
    (h : CompletelyDecomposed U f) :
    ∃ pick : X → ι, CompletelyDecomposed (fun x ↦ U (pick x)) (fun x ↦ f (pick x)) := by
  classical
  choose pick y hy hi using h
  exact ⟨pick, fun x ↦ ⟨x, y x, hy x, hi x⟩⟩

/-- The selected family refines the original by identity maps, with the actual arrow equation. -/
lemma refinement_eq {ι : Type w} {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ X)
    (pick : X → ι) (x : X) : 𝟙 (U (pick x)) ≫ f (pick x) = f (pick x) := Category.id_comp _

lemma empty_iff {ι : Type w} [IsEmpty ι] (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) :
    CompletelyDecomposed U f ↔ IsEmpty X := by
  constructor
  · intro h
    exact ⟨fun x ↦ (h x).elim fun i _ ↦ isEmptyElim i⟩
  · intro h x
    exact h.false x |>.elim
end AlgebraicGeometry.Nisnevich
