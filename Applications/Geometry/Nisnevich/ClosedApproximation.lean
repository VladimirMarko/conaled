import Applications.Geometry.IdealSheafApproximation
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
import Mathlib.CategoryTheory.Limits.Preorder
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Adjunction.Limits

/-! Actual cofiltered limits of closed subschemes and descent along them.
The limit is the subscheme of the supremum ideal, with its native inclusions. -/
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Preorder
universe u
namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
variable {X : Scheme.{u}} {J : Type u} [Category.{u} J]
  (F : J ⥤ X.IdealSheafData)

/-- The supremum of the ideals, with its structural inclusions. -/
noncomputable def idealCocone : Cocone F :=
  coconeOfUpperBound F (x := ⨆ j, F.obj j) (by
    rintro _ ⟨j, rfl⟩
    exact le_iSup F.obj j)

/-- The supremum cocone has the colimit universal property in ideal sheaves. -/
noncomputable def idealCoconeIsColimit : IsColimit (idealCocone F) :=
  isColimitOfIsLUB F (idealCocone F) (by
    exact isLUB_iSup)

/-- The scheme cone obtained from the ideal supremum and closed inclusions. -/
noncomputable def closedCone : Cone
    (F.op ⋙ Scheme.IdealSheafData.subschemeFunctor X ⋙ Over.forget X) :=
  (Over.forget X).mapCone
    ((Scheme.IdealSheafData.subschemeFunctor X).mapCone (idealCocone F).op)

/-- The closed intersection cone is limiting in schemes, not merely on supports. -/
noncomputable def closedConeIsLimit [IsFiltered J] : IsLimit (closedCone F) := by
  let := X.kerAdjunction.rightOp.isRightAdjoint
  exact isLimitOfPreserves (Over.forget X)
    (isLimitOfPreserves (Scheme.IdealSheafData.subschemeFunctor X) (idealCoconeIsColimit F).op)

@[simp] lemma closedCone_pt : (closedCone F).pt = (⨆ j, F.obj j).subscheme := rfl
@[simp] lemma closedCone_π (j : Jᵒᵖ) : (closedCone F).π.app j =
    Scheme.IdealSheafData.inclusion (le_iSup F.obj j.unop) := rfl
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
variable {X Y : Scheme.{u}} {J : Type u} [Category.{u} J] [IsFiltered J]
  (F : J ⥤ X.IdealSheafData)

set_option backward.isDefEq.respectTransparency false in
/-- A section over the closed intersection descends to an actual stage.
This descends one map; descent of a whole finite filtration is a separate result. -/
lemma section_descends [CompactSpace X] [QuasiSeparatedSpace X]
    (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (a : (⨆ j, F.obj j).subscheme ⟶ Y)
    (ha : a ≫ f = (⨆ j, F.obj j).subschemeι) :
    ∃ (j : J) (b : (F.obj j).subscheme ⟶ Y),
      Scheme.IdealSheafData.inclusion (le_iSup F.obj j) ≫ b = a ∧
      b ≫ f = (F.obj j).subschemeι := by
  let D := F.op ⋙ Scheme.IdealSheafData.subschemeFunctor X ⋙ Over.forget X
  let t : D ⟶ (Functor.const Jᵒᵖ).obj X :=
    { app j := (F.obj j.unop).subschemeι
      naturality := by
        intro i j e
        change Scheme.IdealSheafData.inclusion _ ≫ _ = _ ≫ 𝟙 X
        simp }
  have (j : Jᵒᵖ) : CompactSpace (D.obj j) :=
    QuasiCompact.compactSpace_of_compactSpace (F.obj j.unop).subschemeι
  have (j : Jᵒᵖ) : QuasiSeparatedSpace (D.obj j) :=
    quasiSeparatedSpace_of_quasiSeparated (F.obj j.unop).subschemeι
  have {i j : Jᵒᵖ} (e : i ⟶ j) : IsAffineHom (D.map e) := by
    change IsAffineHom (Scheme.IdealSheafData.inclusion (F.map e.unop).le)
    infer_instance
  have hc : (closedCone F).π ≫ t = (Functor.const Jᵒᵖ).map (a ≫ f) := by
    ext j
    change Scheme.IdealSheafData.inclusion _ ≫ _ = a ≫ f
    simpa [t] using ha.symm
  obtain ⟨j, b, hb, hb'⟩ := Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation
    D t f (closedCone F) (closedConeIsLimit F) a hc
  exact ⟨j.unop, b, hb, hb'⟩
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
variable {X : Scheme.{u}} {J : Type u} [Category.{u} J] [IsFiltered J]
  (F : J ⥤ X.IdealSheafData)
set_option backward.isDefEq.respectTransparency false in
/-- Emptiness of a closed intersection over a quasi-compact base holds at some stage. -/
lemma exists_empty_stage [CompactSpace X] [IsEmpty (⨆ j, F.obj j).subscheme] :
    ∃ j, IsEmpty (F.obj j).subscheme := by
  classical
  by_contra! h
  let D := F.op ⋙ Scheme.IdealSheafData.subschemeFunctor X ⋙ Over.forget X
  have (j : Jᵒᵖ) : Nonempty (D.obj j) := h j.unop
  have (j : Jᵒᵖ) : CompactSpace (D.obj j) :=
    QuasiCompact.compactSpace_of_compactSpace (F.obj j.unop).subschemeι
  have {i j : Jᵒᵖ} (e : i ⟶ j) : IsAffineHom (D.map e) := by
    change IsAffineHom (Scheme.IdealSheafData.inclusion (F.map e.unop).le)
    infer_instance
  have hn := Scheme.nonempty_of_isLimit D (closedCone F) (closedConeIsLimit F)
  exact not_nonempty_iff.mpr (inferInstance : IsEmpty (⨆ j, F.obj j).subscheme) hn
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

open CategoryTheory.Functor
namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
variable {X Y : Scheme.{u}} {J : Type u} [Category.{u} J] [IsFiltered J]
  (F : J ⥤ X.IdealSheafData)
/-- The inverse diagram of actual closed schemes attached to the ideal diagram. -/
noncomputable abbrev diagram := F.op ⋙ Scheme.IdealSheafData.subschemeFunctor X ⋙ Over.forget X
/-- The structural maps to the fixed ambient scheme. -/
noncomputable def toBase : diagram F ⟶ (Functor.const Jᵒᵖ).obj X :=
  { app j := (F.obj j.unop).subschemeι
    naturality := by
      intro i j e
      change Scheme.IdealSheafData.inclusion _ ≫ _ = _ ≫ 𝟙 X
      simp }

set_option backward.isDefEq.respectTransparency false in
/-- Sections on a compact open stratum of a closed intersection descend, with
both their limit comparison and ambient-base equations. -/
lemma open_section_descends [QuasiSeparatedSpace X]
    (j₀ : Jᵒᵖ) (U : ((diagram F).obj j₀).Opens) (hU : IsCompact (U : Set ((diagram F).obj j₀)))
    (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (a : (opensCone (diagram F) (closedCone F) j₀ U).pt ⟶ Y)
    (ha : a ≫ f = ((closedCone F).π.app j₀ ⁻¹ᵁ U).ι ≫ (⨆ j, F.obj j).subschemeι) :
    ∃ (k : Over j₀) (b : (opensDiagram (diagram F) j₀ U).obj k ⟶ Y),
      (opensCone (diagram F) (closedCone F) j₀ U).π.app k ≫ b = a ∧
      b ≫ f = ((opensDiagramι (diagram F) j₀ U).app k) ≫ (toBase F).app k.left := by
  let D := diagram F
  let E := opensDiagram D j₀ U
  let c := opensCone D (closedCone F) j₀ U
  let t : E ⟶ (Functor.const (Over j₀)).obj X :=
    opensDiagramι D j₀ U ≫ whiskerLeft (Over.forget j₀) (toBase F)
  have {i j : Jᵒᵖ} (e : i ⟶ j) : IsAffineHom (D.map e) := by
    change IsAffineHom (Scheme.IdealSheafData.inclusion (F.map e.unop).le)
    infer_instance
  have (k : Over j₀) : CompactSpace (E.obj k) := by
    apply isCompact_iff_compactSpace.mp
    exact QuasiCompact.isCompact_preimage (f := D.map k.hom) U U.isOpen hU
  have (k : Over j₀) : QuasiSeparatedSpace (E.obj k) := by
    have : QuasiSeparatedSpace (D.obj k.left) :=
      quasiSeparatedSpace_of_quasiSeparated (F.obj k.left.unop).subschemeι
    exact quasiSeparatedSpace_of_quasiSeparated (D.map k.hom ⁻¹ᵁ U).ι
  have hc : c.π ≫ t = (Functor.const _).map (a ≫ f) := by
    ext k
    dsimp [c, t, opensCone, opensDiagramι]
    rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
    change ((closedCone F).π.app j₀ ⁻¹ᵁ U).ι ≫
      Scheme.IdealSheafData.inclusion (le_iSup F.obj k.left.unop) ≫
      (F.obj k.left.unop).subschemeι = a ≫ f
    rw [Scheme.IdealSheafData.inclusion_subschemeι]
    exact ha.symm
  exact Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation E t f c
    (isLimitOpensCone D (closedCone F) (closedConeIsLimit F) j₀ U) a hc
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation

namespace AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
variable {X Y : Scheme.{u}} {J : Type u} [Category.{u} J] [IsFiltered J]
  (F : J ⥤ X.IdealSheafData)
/-- Intersect every closed stage with one fixed closed subscheme of the ambient scheme. -/
noncomputable def intersect (K : X.IdealSheafData) : J ⥤ X.IdealSheafData where
  obj j := F.obj j ⊔ K
  map e := homOfLE (sup_le_sup_right (F.map e).le K)

set_option backward.isDefEq.respectTransparency false in
/-- Open and closed stratum sections descend to the same stage, preserving
comparison maps and structural equations. The closed ideal is fixed on the ambient
scheme; extending an arbitrary ideal from the limit is a separate prerequisite. -/
lemma simultaneous_sections_descend [CompactSpace X] [QuasiSeparatedSpace X]
    (K : X.IdealSheafData) (j₀ : Jᵒᵖ)
    (U : ((diagram F).obj j₀).Opens) (hU : IsCompact (U : Set ((diagram F).obj j₀)))
    (f : Y ⟶ X) [LocallyOfFinitePresentation f]
    (a : (opensCone (diagram F) (closedCone F) j₀ U).pt ⟶ Y)
    (ha : a ≫ f = ((closedCone F).π.app j₀ ⁻¹ᵁ U).ι ≫ (⨆ j, F.obj j).subschemeι)
    (b : (⨆ j, (intersect F K).obj j).subscheme ⟶ Y)
    (hb : b ≫ f = (⨆ j, (intersect F K).obj j).subschemeι) :
    ∃ (k : Over j₀) (a' : (opensDiagram (diagram F) j₀ U).obj k ⟶ Y)
      (b' : ((intersect F K).obj k.left.unop).subscheme ⟶ Y),
      (opensCone (diagram F) (closedCone F) j₀ U).π.app k ≫ a' = a ∧
      a' ≫ f = (opensDiagramι (diagram F) j₀ U).app k ≫ (toBase F).app k.left ∧
      inclusion (le_iSup (intersect F K).obj k.left.unop) ≫ b' = b ∧
      b' ≫ f = ((intersect F K).obj k.left.unop).subschemeι := by
  obtain ⟨k, a', ha', haf⟩ := open_section_descends F j₀ U hU f a ha
  obtain ⟨j, b', hb', hbf⟩ := section_descends (intersect F K) f b hb
  let l := IsCofiltered.min k.left (op j)
  let p : l ⟶ k.left := IsCofiltered.minToLeft _ _
  let q : l ⟶ op j := IsCofiltered.minToRight _ _
  let k' : Over j₀ := Over.mk (p ≫ k.hom)
  let e : k' ⟶ k := Over.homMk p
  let d : ((intersect F K).obj l.unop).subscheme ⟶ ((intersect F K).obj j).subscheme :=
    inclusion ((intersect F K).map q.unop).le
  refine ⟨k', (opensDiagram (diagram F) j₀ U).map e ≫ a', d ≫ b', ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, (opensCone (diagram F) (closedCone F) j₀ U).w e, ha']
  · rw [Category.assoc, haf]
    have h := (opensDiagramι (diagram F) j₀ U ≫
      Functor.whiskerLeft (Over.forget j₀) (toBase F)).naturality e
    simpa using h
  · change inclusion _ ≫ inclusion _ ≫ b' = b
    rw [← Category.assoc, inclusion_comp, hb']
  · rw [Category.assoc, hbf]
    exact inclusion_subschemeι _
end AlgebraicGeometry.Scheme.IdealSheafData.ClosedApproximation
