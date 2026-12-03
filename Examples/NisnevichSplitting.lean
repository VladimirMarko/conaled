import Applications.Geometry.Nisnevich.SmoothSquareTopology
import Mathlib.CategoryTheory.Sites.Finite
import Applications.Geometry.Nisnevich.Quadratic
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Examples.EtaleNilLift
import Examples.NisnevichSquares
import Applications.Geometry.Nisnevich.Separators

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

namespace Examples.NisnevichSplitting
open AlgebraicGeometry.Nisnevich AlgebraicGeometry.Nisnevich.Quadratic
noncomputable section

/-- The existence theorem constructs a filtration from the quadratic cover itself. -/
lemma quadratic_sequence_exists : Nonempty (SplittingSequence coverMap) := by
  have hc := (family_iff members arrows).mp covering
  let (i : Bool) : Etale (arrows i) := hc.2 i
  exact hc.1.exists_splitting_coproduct_of_qcqs

/-- Infinitely many original labels do not impose a compactness premise on the coproduct source. -/
lemma repeated_quadratic_finite_subfamily :
    ∃ S : Finset (ℕ × Bool),
      CompletelyDecomposed (fun i : S ↦ members i.1.2) (fun i ↦ arrows i.1.2) := by
  have hc := (family_iff members arrows).mp covering
  let (i : ℕ × Bool) : Etale (arrows i.2) := hc.2 i.2
  have hr : CompletelyDecomposed (fun i : ℕ × Bool ↦ members i.2) (fun i ↦ arrows i.2) := by
    intro x
    obtain ⟨i, y, hy, hi⟩ := hc.1 x
    exact ⟨(0, i), y, hy, hi⟩
  exact hr.exists_finite_subfamily_of_qcqs

/-- The quadratic cover has actual affine refinement maps with their original Bool labels. -/
lemma quadratic_finite_affine_refinement :
    ∃ (n : ℕ) (label : Fin n → Bool) (W : Fin n → Scheme) (g : ∀ j, W j ⟶ members (label j)),
      (∀ j, IsAffine (W j) ∧ IsOpenImmersion (g j) ∧ Etale (g j ≫ arrows (label j)) ∧
        QuasiCompact (g j ≫ arrows (label j)) ∧ QuasiSeparated (g j ≫ arrows (label j))) ∧
      CompletelyDecomposed W (fun j ↦ g j ≫ arrows (label j)) := by
  have hc := (family_iff members arrows).mp covering
  let (i : Bool) : Etale (arrows i) := hc.2 i
  exact hc.1.exists_finite_affine_refinement_of_qcqs

/-- The construction applies to the non-Noetherian, nonnilpotent-nilradical ring
used by the arbitrary nil-ideal lifting control. -/
lemma nonnoetherian_splitting :
    ¬ IsNoetherianRing EtaleNilControl.B ∧
      Nonempty (SplittingSequence (Sigma.desc (fun _ : Bool ↦ 𝟙 (Spec (.of EtaleNilControl.B))))) := by
  refine ⟨EtaleNilControl.not_noetherian, ?_⟩
  apply CompletelyDecomposed.exists_splitting_coproduct_of_qcqs
  intro x
  exact ⟨false, x, rfl, inferInstance⟩

/-- Empty bases are included in the general existence theorem. -/
example {X Y : Scheme} [CompactSpace X] [QuasiSeparatedSpace X] [IsEmpty X]
    (f : Y ⟶ X) [Etale f] : Nonempty (SplittingSequence f) :=
  exists_splitting_of_qcqs f (fun x ↦ isEmptyElim x)
end
end Examples.NisnevichSplitting

namespace Examples.NisnevichInfiniteComponents
open AlgebraicGeometry.Nisnevich
noncomputable abbrev points : ℕ → Scheme := fun _ ↦ Spec (.of ℚ)
noncomputable abbrev space : Scheme := ∐ points
noncomputable abbrev components : ∀ n, points n ⟶ space := Sigma.ι points
lemma component_cover : IsCover points components :=
  zariski_precoverage_le _ (sigmaOpenCover points).mem₀

noncomputable def finiteNis : Pretopology Scheme := precoverage.toPretopology ⊓ Pretopology.finite Scheme
lemma square_le_finiteNis : schemeSquarePrecoverage.{0} ≤ finiteNis.toPrecoverage := by
  intro X R hR
  refine ⟨openSquarePrecoverage_le X (Or.inr hR), ?_⟩
  cases hR with
  | empty _ => simp [Pretopology.finite, Precoverage.finite, Presieve.uncurry]
  | distinguished i p _ => exact Precoverage.ofArrows_mem_finite _ _

lemma no_finite_cover_refinement (R : Presieve space) (hR : R ∈ finiteNis space)
    (hle : R ≤ Sieve.ofArrows points components) : False := by
  classical
  let J := R.uncurry
  have hfin : R.uncurry.Finite := hR.2
  let : Fintype J := hfin.fintype
  let V : J → Scheme := fun j ↦ j.1.1
  let f : ∀ j, V j ⟶ space := fun j ↦ j.1.2
  have he : Presieve.ofArrows V f = R := by
    funext Y g
    apply propext
    constructor
    · rintro ⟨j⟩
      exact j.2
    · intro h
      change Presieve.ofArrows V f (f ⟨⟨Y,g⟩,h⟩)
      constructor
  have hc : CompletelyDecomposed V f := (family_iff _ _).mp (he.symm ▸ hR.1) |>.1
  have hl (j : J) : ∃ (n : ℕ) (a : V j ⟶ points n), f j = a ≫ components n :=
    (Sieve.mem_ofArrows_iff _ _ _).mp (hle _ _ j.2)
  choose label a ha using hl
  obtain ⟨n, hn⟩ := (Set.finite_range label).exists_notMem
  let x : Spec (.of ℚ) := (⊥ : PrimeSpectrum ℚ)
  obtain ⟨j, y, hy, _⟩ := hc (components n x)
  have hy' : components (label j) (a j y) = components n x := by
    rw [ha j] at hy
    exact hy
  have heq : label j = n := congrArg Sigma.fst ((sigmaι_eq_iff points _ _ _ _).mp hy')
  exact hn ⟨j, heq⟩

/-- Infinitely many components require arbitrary opens; square-only generation cannot cover them. -/
lemma component_cover_not_square_generated :
    Sieve.ofArrows points components ∉ schemeSquarePrecoverage.toGrothendieck space := by
  intro h
  have hle : schemeSquarePrecoverage.toGrothendieck ≤ finiteNis.toGrothendieck := by
    rw [Precoverage.toGrothendieck_le_iff_le_toPrecoverage]
    intro X R hR
    exact (finiteNis.mem_toGrothendieck _ _).mpr ⟨R, square_le_finiteNis X hR, Sieve.le_generate R⟩
  obtain ⟨R, hR, hle⟩ := (finiteNis.mem_toGrothendieck _ _).mp (hle space h)
  exact no_finite_cover_refinement R hR hle
end Examples.NisnevichInfiniteComponents

namespace Examples.NisnevichSplitting
open AlgebraicGeometry.Nisnevich AlgebraicGeometry.Nisnevich.Quadratic
open Opposite
noncomputable section
universe w uA vA

def qcqsTarget : QcqsScheme := QcqsScheme.mk line
def qcqsMembers (i : Bool) : QcqsScheme := QcqsScheme.mk (members i)
def qcqsArrows (i : Bool) : qcqsMembers i ⟶ qcqsTarget := ObjectProperty.homMk (arrows i)

/-- The actual nonmono quadratic family covers in the square-generated qcqs topology. -/
lemma quadratic_qcqs_square_cover :
    Sieve.ofArrows qcqsMembers qcqsArrows ∈ QcqsScheme.squareTopology qcqsTarget ∧ ¬ Mono leg := by
  refine ⟨QcqsScheme.family_cover_in_squareTopology qcqsMembers qcqsArrows ?_,
    Examples.NisnevichSquares.quadratic_not_mono⟩
  apply (QcqsScheme.family_iff _ _).mpr
  exact (family_iff members arrows).mp covering

/-- Original smoothFP objects and their over-base arrows survive the comparison. -/
lemma quadratic_smooth_square_cover : Sieve.ofArrows siteMembers siteArrows ∈
    Motivic.SmoothSite.Nisnevich.squareTopology (Spec (.of ℚ)) target :=
  Motivic.SmoothSite.Nisnevich.family_cover_in_squareTopology siteMembers siteArrows siteCover

/-- The same quadratic cover is covered by the all-schemes open-and-square comparison. -/
lemma quadratic_open_square_cover : Sieve.ofArrows members arrows ∈ openSquareTopology line :=
  family_cover_in_openSquareTopology members arrows covering

/-- Arbitrary categorical coefficients use ordinary excision on the actual quadratic square. -/
example {A : Type uA} [Category.{vA} A] (F : Schemeᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf openSquareTopology F) :
    (Examples.NisnevichSquares.quadraticSquare.op.map F).IsPullback :=
  openSquareTopology_excision _ F hF

/-- The full smooth-site comparison also supplies degreewise simplicial excision. -/
example (P : (Motivic.SmoothSite (Spec (.of ℚ)))ᵒᵖ ⥤ SSet.{w})
    (hP : ∀ n : SimplexCategoryᵒᵖ, Presheaf.IsSheaf
      (Motivic.SmoothSite.Nisnevich.squareTopology (Spec (.of ℚ))) (P ⋙ (evaluation _ _).obj n))
    (n : SimplexCategoryᵒᵖ) :
    (Examples.NisnevichSquares.siteSquare.op.map (P ⋙ (evaluation _ _).obj n)).IsPullback :=
  Motivic.SmoothSite.Nisnevich.squareTopology_degreewise_excision _ P hP n

/-- A finite topological subcover may fail residue lifting, even for an étale map. -/
lemma finite_topological_cover_is_insufficient : Surjective Separators.leg ∧
    ¬ CompletelyDecomposed (fun _ : Unit ↦ Spec (.of Separators.imaginaryPair.Ring))
      (fun _ ↦ Separators.leg) :=
  ⟨inferInstance, Separators.not_completelyDecomposed⟩
end
end Examples.NisnevichSplitting
