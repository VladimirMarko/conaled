import Applications.Geometry.OrderedFamilyQuadric
import Applications.Geometry.BandProjectiveLine
import Examples.MatroidOrderedCharts

/-! # Observations on the classification of generated lines -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidOrderedFamilies
open CategoryTheory Applications.Matroid PluckerBand MatroidOrderedCharts BandScalarSheaf

abbrev rational := (BandSpace.affineEnrichment ℚ).sheaf

def signed : Family Labels 3 rational :=
  Chart.freeFamily (O := rational) (rankThree.map (BandScheme.globalIso ℚ).inv)

/-- Read actual sections in the global frame. The transposition changes
the sign and the repeated tuple vanishes. -/
theorem signed_sections :
    let read := fun i => (BandScheme.globalIso ℚ).hom (signed.sections i)
    read Sum.inr = 1 ∧ read (Sum.inr ∘ Equiv.swap 0 1) = -1 ∧
      read (fun _ => Sum.inl 0) = 0 := by
  intro read
  have h (i : Fin 3 → Labels) : read i = rankThree.val.val i :=
    congrArg (fun f : BandCat.of ℚ ⟶ BandCat.of ℚ => f (rankThree.val.val i))
      (BandScheme.globalIso ℚ).inv_hom_id
  rw [h,h,h,rankThree.property,rankThree.val.swap _ _ _ (by decide),rankThree.property,
    Coefficients.ring_negative,rankThree.val.repeated _ 0 1 (by decide) rfl]
  exact ⟨rfl,rfl,rfl⟩

def emptyLabels (S : BandSpace.Scheme.{0}) :=
  (rankZeroClassification Empty S).default

theorem positive_empty_labels (S : BandSpace.Scheme.{0})
    (A : Family Empty 1 S.space.enrichment.sheaf) : IsEmpty S.space.toMonoid :=
  A.empty_of_overrank (S := S) (by simp)

theorem excess (S : BandSpace.Scheme.{0})
    (A : Family (Fin 2) 3 S.space.enrichment.sheaf) : IsEmpty S.space.toMonoid :=
  A.empty_of_overrank (S := S) (by simp)

def trivial : Family (Fin 1) 3 (BandSpace.affineEnrichment (ZMod 1)).sheaf :=
  Chart.freeFamily (O := (BandSpace.affineEnrichment (ZMod 1)).sheaf)
    ((default : Chart (fun _ : Fin 3 => (0 : Fin 1)) (ZMod 1)).map
      (BandScheme.globalIso (ZMod 1)).inv)

open BandProjectiveLine in
theorem nonfree :
    ¬ Nonempty (Frame (Six.family family).line.action ⊤) ∧
    (Six.family family).classifier (S := scheme) ≫ quadricGeometryIso.hom = BandProjectiveLine.classifyingMap :=
  ⟨no_global_frame,(Six.classifier_pair (S := scheme) family).trans
    (PluckerBandFamilies.pullback_classifier (S := scheme) BandProjectiveLine.classifyingMap)⟩

end Examples.MatroidOrderedFamilies
