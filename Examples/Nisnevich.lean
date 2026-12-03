import Applications.Geometry.Nisnevich.BaseChange
import Applications.Geometry.Nisnevich.Separators
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Examples.Nisnevich
universe u w v

example {X : Scheme.{u}} {ι : Type w} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) :
    AlgebraicGeometry.Nisnevich.CompletelyDecomposed U f ↔
      AlgebraicGeometry.Nisnevich.FieldLifting U f :=
  AlgebraicGeometry.Nisnevich.completelyDecomposed_iff_fieldLifting U f

example : AlgebraicGeometry.Nisnevich.IsCover (fun i : Empty ↦ nomatch i)
    (fun i ↦ nomatch i) (X := (∅ : Scheme.{u})) :=
  (AlgebraicGeometry.Nisnevich.empty_cover_iff _ _).mpr inferInstance

/-- Both components form a cover, even when the base is disconnected. -/
lemma coprod_cover (X Y : Scheme.{u}) :
    (coprodOpenCover X Y).presieve₀ ∈ AlgebraicGeometry.Nisnevich.precoverage (X ⨿ Y) :=
  AlgebraicGeometry.Nisnevich.zariski_precoverage_le _ (coprodOpenCover X Y).mem₀

/-- One component cannot cover a nonempty other component. -/
lemma left_component_not_cover (X Y : Scheme.{u}) [Nonempty Y] :
    ¬ AlgebraicGeometry.Nisnevich.CompletelyDecomposed (fun _ : Unit ↦ X)
      (fun _ ↦ (coprod.inl : X ⟶ X ⨿ Y)) := by
  intro h
  obtain ⟨_, x, hx, _⟩ := h ((coprod.inr : Y ⟶ X ⨿ Y) (Classical.arbitrary Y))
  have he : Sum.inl x = Sum.inr (Classical.arbitrary Y) :=
    (coprodMk X Y).injective (by simpa only [coprodMk_inl, coprodMk_inr] using hx)
  cases he

example : ¬ AlgebraicGeometry.Nisnevich.CompletelyDecomposed
    (fun _ : Unit ↦ Spec (.of ℂ))
    (fun _ ↦ AlgebraicGeometry.Nisnevich.Separators.complexToReal) :=
  AlgebraicGeometry.Nisnevich.Separators.complex_not_completelyDecomposed
end Examples.Nisnevich
