import Applications.Geometry.Nisnevich.SplittingSequence
import Applications.Geometry.Nisnevich.Quadratic
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-! A non-monomorphic quadratic family with an actual two-step splitting sequence. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Examples.NisnevichSplitting
open AlgebraicGeometry.Nisnevich.Quadratic
open TopologicalSpace AlgebraicGeometry.Nisnevich
noncomputable section

/-- The labelled quadratic Nisnevich family presented by its coproduct. -/
def coverMap : (∐ members) ⟶ line := Sigma.desc arrows

/-- The actual ideal of the selected rational closed point. -/
def closedIdeal : line.IdealSheafData := onePoint.ker

lemma onePoint_fp : LocallyOfFinitePresentation onePoint := by
  rw [onePoint, LocallyOfFinitePresentation.SpecMap_iff]
  apply RingHom.FinitePresentation.of_surjective
  · exact fun q ↦ ⟨Polynomial.C q, by simp⟩
  · change (RingHom.ker (Polynomial.evalRingHom (1 : ℚ))).FG
    rw [Polynomial.ker_evalRingHom]
    exact Submodule.fg_span_singleton _

lemma closedIdeal_fp : LocallyOfFinitePresentation closedIdeal.subschemeι := by
  let := onePoint_fp
  have he : closedIdeal.subschemeι = inv onePoint.toImage ≫ onePoint := by
    apply (cancel_epi onePoint.toImage).mp
    simp [closedIdeal]
  rw [he]
  infer_instance

lemma closedIdeal_complement : closedIdeal.support.compl = punctured := by
  apply SetLike.coe_injective
  change (closedIdeal.support : Set line)ᶜ = (punctured : Set line)
  rw [closedIdeal, Scheme.Hom.support_ker, onePoint.isClosedEmbedding.isClosed_range.closure_eq,
    onePoint_range, compl_compl]

/-- The open member handles the complement, and the quadratic member handles the closed stratum. -/
noncomputable def quadraticSequence : SplittingSequence coverMap := by
  let U : line.Opens := closedIdeal.support.compl
  let s : U.toScheme ⟶ ∐ members :=
    line.homOfLE (le_of_eq closedIdeal_complement) ≫ Sigma.ι members false
  have hs : s ≫ coverMap = U.ι := by
    simp [s, coverMap, arrows, Category.assoc]
  let a : closedIdeal.subscheme ⟶ ∐ members :=
    inv onePoint.toImage ≫ fiberIso.inv ≫ pullback.snd onePoint leg ≫ Sigma.ι members true
  have ha : a ≫ coverMap = closedIdeal.subschemeι := by
    dsimp [a, coverMap]
    rw [Category.assoc, Category.assoc, Category.assoc, Sigma.ι_comp_desc]
    change _ ≫ _ ≫ _ ≫ leg = _
    rw [← pullback.condition, ← Category.assoc fiberIso.inv, ← fiberIso_hom]
    simp only [Iso.inv_hom_id, Category.id_comp]
    apply (cancel_epi onePoint.toImage).mp
    simp [closedIdeal]
  exact SplittingSequence.twoStep coverMap closedIdeal closedIdeal_fp s hs a ha

@[simp] lemma quadraticSequence_length : quadraticSequence.length = 2 := rfl
end
end Examples.NisnevichSplitting

namespace Examples.NisnevichSplitting
open AlgebraicGeometry.Nisnevich AlgebraicGeometry.Nisnevich.Quadratic
universe u
/-- The explicit empty filtration has no stratum, even for an arbitrary source. -/
example {X Y : Scheme.{u}} [IsEmpty X] (f : Y ⟶ X) :
    (SplittingSequence.empty f inferInstance).length = 0 := rfl

/-- The two-step quadratic filtration survives every actual base change. -/
example {X : Scheme} (g : X ⟶ line) :
    (quadraticSequence.baseChange g).length = 2 := by simp

noncomputable section
abbrev Dual := TrivSqZeroExt ℚ ℚ

def epsilon : Dual := TrivSqZeroExt.inr 1
lemma epsilon_ne_zero : epsilon ≠ 0 := by
  intro h
  have he := congrArg TrivSqZeroExt.snd h
  exact (one_ne_zero : (1 : ℚ) ≠ 0) he
lemma epsilon_square : epsilon * epsilon = 0 := by simp [epsilon]

/-- A nonreduced test scheme concentrated at the selected quadratic closed point. -/
def infinitesimalPoint : Spec (.of Dual) ⟶ line :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap ℚ Dual) (1 + epsilon)))

/-- This uses the actual nilpotent thickening, with no reduction of the pullback. -/
def infinitesimalSequence : SplittingSequence (pullback.fst infinitesimalPoint coverMap) :=
  quadraticSequence.baseChange infinitesimalPoint

@[simp] lemma infinitesimalSequence_length : infinitesimalSequence.length = 2 := by
  simp [infinitesimalSequence]

/-- Two field components map to different points of the affine line. -/
def disconnectedPoints : (∐ fun _ : Bool ↦ Spec (.of ℚ)) ⟶ line :=
  Sigma.desc (fun b ↦ Spec.map (CommRingCat.ofHom
    (Polynomial.evalRingHom (if b then (1 : ℚ) else 0))))

lemma different_components (x y : Spec (.of ℚ)) :
    Sigma.ι (fun _ : Bool ↦ Spec (.of ℚ)) false x ≠
      Sigma.ι (fun _ : Bool ↦ Spec (.of ℚ)) true y := by
  intro h
  have he := (sigmaι_eq_iff (fun _ : Bool ↦ Spec (.of ℚ)) false true x y).mp h
  exact Bool.noConfusion (congrArg Sigma.fst he)

/-- Both components are retained by the actual base-changed finite filtration. -/
example : (quadraticSequence.baseChange disconnectedPoints).length = 2 := by simp

/-- Apply whole-filtration descent to the quadratic family along any filtered
system of closed subschemes of the affine line. The stage retains both steps. -/
lemma quadratic_sequence_descends {J : Type} [Category.{0} J] [IsFiltered J]
    (F : J ⥤ line.IdealSheafData) :
    ∃ (j : J) (t : SplittingSequence (pullback.fst (F.obj j).subschemeι coverMap)),
      t.length = 2 := by
  have : Etale coverMap := by
    exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) (fun _ ↦ inferInstance)
  obtain ⟨j, t, ht⟩ := Scheme.IdealSheafData.ClosedApproximation.finite_sequence_descends_of_affine
    F coverMap (quadraticSequence.baseChange (⨆ j, F.obj j).subschemeι)
  exact ⟨j, t, by simpa using ht⟩
end
end Examples.NisnevichSplitting
