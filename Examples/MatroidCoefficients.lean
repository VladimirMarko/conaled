import Applications.Matroid.FusionClosure
import Applications.Matroid.Krasner
import Applications.Matroid.CoefficientRing
import Applications.Geometry.PointedMonoidSemiring
import Applications.Matroid.BlueprintRing
import Applications.Matroid.FieldGrassmannian
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.NatAbs
import Examples.MatroidPresentations
import Examples.CircuitElimination
import Examples.SubmodularRank

/-! # Coefficient information and boundary cases

These cases use the public coordinate constructors, GP laws, scalar quotient and
coefficient maps. The two rational U₂,₄ representations forget to equal Krasner
coordinates but remain distinct projective objects.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.MatroidCoefficients
open Applications.Matroid Applications.Matroid.Coefficients
open FieldPlucker

 def fourColumns (a : ℚ) : Fin 4 → ℚ × ℚ := ![(1,0),(0,1),(1,1),(1,a)]

noncomputable def fourCoordinates (a : ℚ) : PluckerCoordinates ℚ (Fin 4) 2 :=
  rankTwo (fourColumns a) ⟨0,1,by norm_num [minorTwo, fourColumns]⟩

 theorem four_strong (a : ℚ) : (fourCoordinates a).Strong := rankTwo_strong _ _

 theorem parameter_of_scalarEquivalent {a b : ℚ}
    (h : (fourCoordinates a).ScalarEquivalent (fourCoordinates b)) : a = b := by
  obtain ⟨u,h⟩ := h
  have h01 := congrArg (fun p : PluckerCoordinates ℚ (Fin 4) 2 => p ![0,1]) h
  have h03 := congrArg (fun p : PluckerCoordinates ℚ (Fin 4) 2 => p ![0,3]) h
  norm_num [fourCoordinates, rankTwo, minorTwo, fourColumns,
    PluckerCoordinates.scale_apply] at h01 h03
  simpa [← h01] using h03

 theorem rational_projective_separation :
    StrongCoefficientMatroid.mk (fourCoordinates 2) (four_strong 2) ≠
      StrongCoefficientMatroid.mk (fourCoordinates 3) (four_strong 3) := by
  intro h
  have := parameter_of_scalarEquivalent (StrongCoefficientMatroid.mk_eq_mk.mp h)
  norm_num at this

 theorem rational_support_erasure :
    (fourCoordinates 2).map (Krasner.support ℚ) = (fourCoordinates 3).map (Krasner.support ℚ) := by
  ext x
  simp only [PluckerCoordinates.map_apply, Krasner.support_apply, fourCoordinates, rankTwo,
    minorTwo]
  generalize h0 : x 0 = i
  generalize h1 : x 1 = j
  fin_cases i <;> fin_cases j <;> norm_num [fourColumns, Krasner.supportMap]

 theorem rational_projective_erasure :
    StrongCoefficientMatroid.map (Krasner.support ℚ)
      (StrongCoefficientMatroid.mk (fourCoordinates 2) (four_strong 2)) =
    StrongCoefficientMatroid.map (Krasner.support ℚ)
      (StrongCoefficientMatroid.mk (fourCoordinates 3) (four_strong 3)) := by
  apply StrongCoefficientMatroid.mk_eq_mk.mpr
  rw [rational_support_erasure]
  exact PluckerCoordinates.scalarEquivalent_refl _

 theorem projective_erasure_not_injective :
    ¬ Function.Injective (StrongCoefficientMatroid.map (E := Fin 4) (r := 2) (Krasner.support ℚ)) := by
  intro h
  exact rational_projective_separation (h rational_projective_erasure)

noncomputable def lineCoordinates (a : ℚ) : PluckerCoordinates ℚ (Fin 2) 1 :=
  PluckerCoordinates.rankOne ![1,a] ⟨0,by norm_num⟩

 theorem line_strong (a : ℚ) : (lineCoordinates a).Strong := PluckerCoordinates.rankOne_strong _ _

 theorem line_not_scalarEquivalent : ¬ (lineCoordinates 1).ScalarEquivalent (lineCoordinates 2) := by
  rintro ⟨u,h⟩
  have h0 := congrArg (fun p : PluckerCoordinates ℚ (Fin 2) 1 => p ![0]) h
  have h1 := congrArg (fun p : PluckerCoordinates ℚ (Fin 2) 1 => p ![1]) h
  norm_num [lineCoordinates, PluckerCoordinates.rankOne, PluckerCoordinates.scale_apply] at h0 h1
  linarith

noncomputable def labelUnits : Fin 2 → ℚˣ := ![1,Units.mk0 2 (by norm_num)]

 theorem line_label_rescaling : (lineCoordinates 1).rescale labelUnits = lineCoordinates 2 := by
  ext x
  simp only [PluckerCoordinates.rescale_apply]
  simp [lineCoordinates, PluckerCoordinates.rankOne, labelUnits]
  generalize x 0 = i
  fin_cases i <;> norm_num

 theorem empty_rank_zero : Nonempty (StrongCoefficientMatroid ℚ (Fin 0) 0) :=
  ⟨StrongCoefficientMatroid.mk PluckerCoordinates.rankZero PluckerCoordinates.rankZero_strong⟩

 theorem all_loop_rank_zero_unique : Subsingleton (StrongCoefficientMatroid ℚ (Fin 4) 0) :=
  inferInstance

 theorem nonadditive_tract_control : @Tract Krasner inferInstance PairNull.relation := PairNull.tract

 theorem nonadditive_band_rejection : ¬ @Band Krasner inferInstance PairNull.relation :=
  PairNull.not_band

def threeColumns : Fin 3 → ℚ × ℚ := ![(1,0),(0,1),(1,1)]

noncomputable def u23Coordinates : PluckerCoordinates ℚ (Fin 3) 2 :=
  rankTwo threeColumns ⟨0,1,by norm_num [minorTwo,threeColumns]⟩

theorem u23_strong : u23Coordinates.Strong := rankTwo_strong _ _

theorem u23_krasner_strong : (u23Coordinates.map (Krasner.support ℚ)).Strong :=
  u23_strong.map _

def fixtureGround : Set (Fin 4) := {0,1,2}
def fixtureFamily (e : fixtureGround) : ℚ := if e.val = 2 then 0 else 1

theorem fixture_nonzero : ∃ e, fixtureFamily e ≠ 0 :=
  ⟨⟨0,by simp [fixtureGround]⟩,by norm_num [fixtureFamily]⟩

noncomputable def fixtureCoordinates : PluckerCoordinates ℚ fixtureGround 1 :=
  PluckerCoordinates.rankOne fixtureFamily fixture_nonzero

noncomputable def labelledFixture : LabelledStrongMatroid ℚ (Fin 4) where
  ground := fixtureGround
  finite_ground := Set.toFinite _
  rank := 1
  coordinates := StrongCoefficientMatroid.mk fixtureCoordinates
    (PluckerCoordinates.rankOne_strong _ _)

theorem fixture_ground : labelledFixture.native.E = {0,1,2} :=
  LabelledStrongMatroid.native_ground _

theorem fixture_outside : (3 : Fin 4) ∉ labelledFixture.native.E := by
  rw [fixture_ground]
  decide

theorem fixture_loop : labelledFixture.native.IsLoop 2 := by
  let e : fixtureGround := ⟨2,by simp [fixtureGround]⟩
  let emb : fixtureGround ↪ Fin 4 := ⟨Subtype.val,Subtype.val_injective⟩
  have h : ((PluckerCoordinates.rankOne fixtureFamily fixture_nonzero).native
      (PluckerCoordinates.rankOne_strong _ _).weak).IsLoop e :=
    (PluckerCoordinates.rankOne_native_isLoop fixtureFamily fixture_nonzero e).mpr
      (by simp [fixtureFamily,e])
  exact (_root_.Matroid.mapEmbedding_isLoop_iff (f := emb)).mpr h

theorem fixture_base (e : fixtureGround) (he : e.val ≠ 2) :
    labelledFixture.native.IsBase {e.val} := by
  change (((PluckerCoordinates.rankOne fixtureFamily fixture_nonzero).native
    (PluckerCoordinates.rankOne_strong _ _).weak).mapEmbedding
    (⟨Subtype.val,Subtype.val_injective⟩ : fixtureGround ↪ Fin 4)).IsBase {e.val}
  have h : ((PluckerCoordinates.rankOne fixtureFamily fixture_nonzero).native
      (PluckerCoordinates.rankOne_strong _ _).weak).IsBase {e} :=
    (PluckerCoordinates.rankOne_isBase fixtureFamily fixture_nonzero {e}).mpr
      ⟨e,by simp [fixtureFamily,he],rfl⟩
  convert h.mapEmbedding (⟨Subtype.val,Subtype.val_injective⟩ : fixtureGround ↪ Fin 4) using 1;
    simp only [Set.image_singleton]
  rfl

theorem fixture_nonloop_bases :
    labelledFixture.native.IsBase {0} ∧ labelledFixture.native.IsBase {1} :=
  ⟨fixture_base ⟨0,by simp [fixtureGround]⟩ (by decide),
    fixture_base ⟨1,by simp [fixtureGround]⟩ (by decide)⟩

end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid Applications.Matroid.Coefficients

/-- The two distinct nonloops form a circuit: the labelled parallel pair is retained. -/
theorem fixture_parallel_circuit : labelledFixture.native.IsCircuit {0,1} := by
  rw [_root_.Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  constructor
  · convert fixture_nonloop_bases.2.insert_dep (show (0 : Fin 4) ∈
      labelledFixture.native.E \ {1} by rw [fixture_ground]; decide) using 1
  · intro e he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl
    · simpa using fixture_nonloop_bases.2.indep
    · simpa using fixture_nonloop_bases.1.indep

noncomputable def recoveredFixture : LabelledStrongMatroid Krasner (Fin 4) :=
  KrasnerRecovery.ofFiniteMatroid labelledFixture.toFiniteMatroid

 theorem recoveredFixture_boundaries :
    recoveredFixture.ground = fixtureGround ∧
    recoveredFixture.native.IsLoop 2 ∧
    recoveredFixture.native.IsCircuit {0,1} ∧
    3 ∉ recoveredFixture.native.E := by
  have h : recoveredFixture.native = labelledFixture.native :=
    KrasnerRecovery.ofFiniteMatroid_native _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change labelledFixture.native.E = fixtureGround
    exact fixture_ground
  · rw [h]; exact fixture_loop
  · rw [h]; exact fixture_parallel_circuit
  · rw [h]; exact fixture_outside

noncomputable def recoveredU23 : LabelledStrongMatroid Krasner (Fin 3) :=
  KrasnerRecovery.ofFiniteMatroid ⟨MatroidPresentations.u23,inferInstance⟩

 theorem recoveredU23_native : recoveredU23.native = MatroidPresentations.u23 :=
  KrasnerRecovery.ofFiniteMatroid_native _

 theorem recoveredU23_independence :
    recoveredU23.native.Indep {0,1} ∧ ¬ recoveredU23.native.Indep Set.univ := by
  rw [recoveredU23_native]
  constructor
  · simp only [MatroidPresentations.u23, MatroidPresentations.uniform_indep]
    norm_num
  · simp only [MatroidPresentations.u23, MatroidPresentations.uniform_indep]
    simp [Set.ncard_univ]

/-- Both directions of recovery apply to the empty ground and rank-zero objects. -/
noncomputable def recoveredEmpty : LabelledStrongMatroid Krasner (Fin 0) :=
  KrasnerRecovery.ofFiniteMatroid ⟨_root_.Matroid.emptyOn (Fin 0),inferInstance⟩

example : KrasnerRecovery.ofFiniteMatroid
    (KrasnerRecovery.labelledEquiv recoveredEmpty) = recoveredEmpty := by
  change KrasnerRecovery.ofFiniteMatroid recoveredEmpty.toFiniteMatroid = recoveredEmpty
  exact KrasnerRecovery.native_ofFiniteMatroid recoveredEmpty

example (E : Set (Fin 3)) :
    (KrasnerRecovery.ofFiniteMatroid ⟨_root_.Matroid.loopyOn E,inferInstance⟩).native =
      _root_.Matroid.loopyOn E := KrasnerRecovery.ofFiniteMatroid_native _

/-- Full-rank data recovers every independent subset, with no complement convention. -/
example (E I : Set (Fin 3)) :
    (KrasnerRecovery.ofFiniteMatroid ⟨_root_.Matroid.freeOn E,inferInstance⟩).native.Indep I ↔
      I ⊆ E := by simp
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid

/-- A directly prescribed circuit is retained by the coefficient recovery route. -/
example {α : Type*} (E C : Set α) (hE : E.Finite) (hCE : C ⊆ E) (hC : C.Nonempty) :
    (KrasnerRecovery.ofFiniteMatroid
      ⟨(CircuitElimination.singleCircuit E C hE hCE hC).matroid,inferInstance⟩).native.IsCircuit C := by
  simp [CircuitEliminationPresentation.matroid_isCircuit, CircuitElimination.singleCircuit]

/-- Direct truncated-cardinality data retains every rank value after recovery. -/
example (X : Set (Fin 3)) :
    (KrasnerRecovery.ofFiniteMatroid
      ⟨(SubmodularRank.uniformRank Set.univ (Set.toFinite _) 2).matroid,inferInstance⟩).native.eRk X =
        (min 2 X.ncard : ℕ) := by
  simp [SubmodularRankPresentation.matroid_eRk, SubmodularRank.uniformRank]
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid

/-- Three basis columns and three pair sums exercise length-four GP relations. -/
def sixColumns (k : Type*) [Field k] : Fin 6 → Fin 3 → k :=
  ![![1,0,0], ![0,1,0], ![0,0,1], ![1,1,0], ![1,0,1], ![0,1,1]]

theorem sixColumns_minor (k : Type*) [Field k] :
    FieldPlucker.minor (sixColumns k) ![0,1,2] = 1 := by
  change (Matrix.of (fun i j => sixColumns k (![0,1,2] i) j)).det = 1
  rw [Matrix.det_fin_three]
  norm_num [sixColumns]

noncomputable def sixCoordinates (k : Type*) [Field k] : PluckerCoordinates k (Fin 6) 3 :=
  FieldPlucker.maximalMinors (sixColumns k) ⟨![0,1,2],by rw [sixColumns_minor]; exact one_ne_zero⟩

 theorem sixCoordinates_strong (k : Type*) [Field k] : (sixCoordinates k).Strong :=
  FieldPlucker.maximalMinors_strong _ _

example : (sixCoordinates ℚ).Strong := sixCoordinates_strong ℚ
example : (sixCoordinates (ZMod 2)).Strong := sixCoordinates_strong (ZMod 2)

/-- Repeated-label vanishing remains explicit in characteristic two. -/
example : sixCoordinates (ZMod 2) ![0,0,2] = 0 :=
  (sixCoordinates (ZMod 2)).repeated _ 0 1 (by decide) (by rfl)

example : Module.finrank ℚ (FieldPlucker.rowSpace (sixColumns ℚ)) = 3 :=
  FieldPlucker.rowSpace_finrank _ ⟨![0,1,2],by rw [sixColumns_minor]; exact one_ne_zero⟩

/-- The weak quotient route retains the previously checked loop and parallel labels. -/
example : (KrasnerRecovery.weakLabelledEquiv.symm labelledFixture.toFiniteMatroid).native =
    labelledFixture.native := KrasnerRecovery.weakLabelledEquiv_symm_native _
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid Applications.Matroid.Coefficients

/-- The chart reconstructs every minor of the retained four-column configurations. -/
theorem four_chart_recovers (a : ℚ) (x : Fin 2 → Fin 4) :
    FieldPlucker.minor (FieldPlucker.chart (fourCoordinates a) ![0,1]) x = fourCoordinates a x := by
  have hb : fourCoordinates a ![0,1] = 1 := by
    norm_num [fourCoordinates, FieldPlucker.rankTwo, FieldPlucker.minorTwo, fourColumns]
  rw [FieldPlucker.minor_chart _ (four_strong a) _ (by rw [hb]; exact one_ne_zero), hb, div_one]

/-- Distinct projective realizations recover distinct actual rank-two subspaces. -/
theorem rational_subspace_separation :
    FieldPlucker.toSubspace (StrongCoefficientMatroid.mk (fourCoordinates 2) (four_strong 2)) ≠
    FieldPlucker.toSubspace (StrongCoefficientMatroid.mk (fourCoordinates 3) (four_strong 3)) := by
  intro h
  exact rational_projective_separation (FieldPlucker.subspaceEquiv.injective h)

example : FieldPlucker.toSubspace
    (StrongCoefficientMatroid.mk (PluckerCoordinates.rankZero (F := ℚ) (E := Fin 0))
      PluckerCoordinates.rankZero_strong) = ⟨⊥,by simp⟩ := rfl

example : FieldPlucker.toSubspace
    (StrongCoefficientMatroid.mk (PluckerCoordinates.rankZero (F := ℚ) (E := Fin 3))
      PluckerCoordinates.rankZero_strong) = ⟨⊥,by simp⟩ := rfl

/-- Full subspace rank is r, rather than quotient rank r. -/
example : FieldPlucker.toSubspace
    (FieldPlucker.ofSubspace (⟨⊤,by simp⟩ : FieldPlucker.RankSubspace ℚ (Fin 3) 3)) =
      ⟨⊤,by simp⟩ := FieldPlucker.toSubspace_ofSubspace _

example : IsEmpty (FieldPlucker.RankSubspace ℚ (Fin 3) 4) :=
  ⟨fun W => by have h := W.rank_le_card; norm_num at h⟩

/-- Extension includes arbitrary target-field multiples, not merely source-field values. -/
example {K : Type*} [Field K] (f : ℚ →+* K) (t : K) :
    (fun _ : Fin 1 => t) ∈ FieldPlucker.scalarSpan f (⊤ : Submodule ℚ (Fin 1 → ℚ)) := by
  have h : (fun _ : Fin 1 => (1 : K)) ∈
      FieldPlucker.scalarSpan f (⊤ : Submodule ℚ (Fin 1 → ℚ)) := by
    apply Submodule.subset_span
    exact ⟨⟨fun _ => 1, Submodule.mem_top⟩,by ext; simp⟩
  simpa only [Pi.smul_def, smul_eq_mul, mul_one] using
    (FieldPlucker.scalarSpan f (⊤ : Submodule ℚ (Fin 1 → ℚ))).smul_mem t h

example {K : Type*} [Field K] (f : ℚ →+* K) :
    FieldPlucker.toSubspace (StrongCoefficientMatroid.map (Hom.ofRingHom f)
      (StrongCoefficientMatroid.mk (fourCoordinates 2) (four_strong 2))) =
    FieldPlucker.scalarExtend f
      (FieldPlucker.toSubspace (StrongCoefficientMatroid.mk (fourCoordinates 2) (four_strong 2))) :=
  FieldPlucker.toSubspace_map f _
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid Applications.Matroid.FieldPlucker

/-- A row vector and a column-dependency vector describe different subspaces. -/
def weightedLine : Fin 2 → Fin 1 → ℚ := fun e _ => ![1, 2] e

theorem weightedLine_minor : ∃ x, minor weightedLine x ≠ 0 :=
  ⟨fun _ => 0, by
    change Matrix.det (Matrix.of fun _ _ : Fin 1 => (1 : ℚ)) ≠ 0
    rw [Matrix.det_fin_one]
    norm_num⟩

example : (![1, 2] : Fin 2 → ℚ) ∈ rowSpace weightedLine :=
  Submodule.subset_span ⟨0, rfl⟩

example : (![-2, 1] : Fin 2 → ℚ) ∈ dependencySpace weightedLine := by
  simp [mem_dependencySpace, weightedLine, Fin.sum_univ_two]

example : (![1, 2] : Fin 2 → ℚ) ∉ dependencySpace weightedLine := by
  norm_num [mem_dependencySpace, weightedLine, Fin.sum_univ_two]

example : dependencySpace weightedLine =
    Submodule.span ℚ {(![-2, 1] : Fin 2 → ℚ)} := by
  apply le_antisymm
  · intro x hx
    have h := (mem_dependencySpace weightedLine x).mp hx 0
    simp only [weightedLine, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul] at h
    have he : x = x 1 • (![-2, 1] : Fin 2 → ℚ) := by
      ext e
      fin_cases e
      · change x 0 = x 1 * (-2)
        linarith
      · simp
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · apply Submodule.span_le.mpr
    rintro _ rfl
    simp [mem_dependencySpace, weightedLine, Fin.sum_univ_two]

example : Module.finrank ℚ (dependencySpace weightedLine) = 1 := by
  simpa using dependencySpace_finrank weightedLine weightedLine_minor

example : (dependencyGrassmannian weightedLine weightedLine_minor).toSubmodule =
    dependencySpace weightedLine := rfl

example : (grassmannianEquiv (k := ℚ) (E := Fin 3) (r := 0) (by omega)
    ⟨⊥,by simp⟩).toSubmodule = ⊥ := rfl

example : (grassmannianEquiv (k := ℚ) (E := Fin 3) (r := 3) (by simp)
    ⟨⊤,by simp⟩).toSubmodule = ⊤ := rfl

example : (grassmannianEquiv (k := ℚ) (E := Fin 0) (r := 0) (by simp)).symm
    (toGrassmannian (⟨⊥,by simp⟩ : RankSubspace ℚ (Fin 0) 0)) = ⟨⊥,by simp⟩ :=
  (grassmannianEquiv (by simp)).symm_apply_apply _

/-- Truncated subtraction gives a nonempty native target even at an impossible source rank. -/
example : Nonempty (Module.Grassmannian ℚ (Fin 3 → ℚ) (3 - 4)) :=
  ⟨toGrassmannian (r := 3) (⟨⊤,by simp⟩ : RankSubspace ℚ (Fin 3) 3)⟩
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid Applications.Matroid.FieldPlucker

example {k : Type*} [Field k] :
    dependencySpace (fun _ : Fin 3 => (fun i : Fin 0 => Fin.elim0 i) : Fin 3 → Fin 0 → k) = ⊤ := by
  ext x
  simp [mem_dependencySpace]

example {k : Type*} [Field k] :
    dependencySpace (fun e i : Fin 3 => (if e = i then 1 else 0 : k)) = ⊥ := by
  classical
  ext x
  simp only [mem_dependencySpace, Submodule.mem_bot]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact funext_iff.symm

example : (coefficientGrassmannianEquiv (k := ℚ) (E := Fin 4) (r := 2) (by decide)).symm
    (coefficientGrassmannianEquiv (by decide)
      (StrongCoefficientMatroid.mk (fourCoordinates 2) (four_strong 2))) =
      StrongCoefficientMatroid.mk (fourCoordinates 2) (four_strong 2) :=
  (coefficientGrassmannianEquiv (by decide)).symm_apply_apply _
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid Applications.Matroid.Coefficients

example {R S : Type*} [CommRing R] [CommRing S] (f : Hom R S) (a b : R) :
    f (a + b) = f a + f b := f.map_add a b

example {R S : Type*} [CommRing R] [CommRing S] (f : Hom R S) :
    Hom.ofRingHom f.toRingHom = f := Hom.ofRingHom_toRingHom f

example {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (Hom.ofRingHom f).toRingHom = f := Hom.toRingHom_ofRingHom f

example (z : ℤ) : UniversalRing.ringEquiv ℤ (UniversalRing.unit ℤ z) = z :=
  UniversalRing.ringEquiv_unit z

example (q : ℚ) : UniversalRing.ringEquiv ℚ (UniversalRing.unit ℚ q) = q :=
  UniversalRing.ringEquiv_unit q

/-- Ordinary recovery includes zero divisors. -/
example (x : ZMod 4) : UniversalRing.ringEquiv (ZMod 4) (UniversalRing.unit (ZMod 4) x) = x :=
  UniversalRing.ringEquiv_unit x

/-- The trivial ring is included; no nontriviality is assumed. -/
example (x : UniversalRing.Extension (ZMod 1)) :
    (UniversalRing.ringEquiv (ZMod 1)).symm (UniversalRing.ringEquiv (ZMod 1) x) = x :=
  (UniversalRing.ringEquiv (ZMod 1)).symm_apply_apply x

example {B R : Type*} [CommMonoidWithZero B] [NullRelation B] [CommRing R] (f : Hom B R) :
    UniversalRing.restrict (UniversalRing.lift f) = f :=
  UniversalRing.homEquiv.apply_symm_apply f

example : (UniversalRing.ringEquiv ℚ).toRingHom.comp
    (UniversalRing.map (Hom.ofRingHom (Int.castRingHom ℚ))) =
    (Int.castRingHom ℚ).comp (UniversalRing.ringEquiv ℤ).toRingHom :=
  UniversalRing.ringEquiv_natural _

example {k K : Type*} [Field k] [Field K] (f : Hom k K)
    (P : StrongCoefficientMatroid k (Fin 4) 2) :
    FieldPlucker.toSubspace (StrongCoefficientMatroid.map f P) =
      FieldPlucker.scalarExtend f.toRingHom (FieldPlucker.toSubspace P) :=
  FieldPlucker.toSubspace_map_hom f P

/-- Ring extension loses Krasner information: its null pair and triple force 1=0. -/
theorem krasner_universalRing_one_eq_zero :
    (1 : UniversalRing.Extension Krasner) = 0 := by
  have hp : IsNull ((1 : Krasner) ::ₘ 1 ::ₘ 0) := by
    norm_num [Krasner.null_iff, nonzeroCount_cons]
  have ht : IsNull ((1 : Krasner) ::ₘ 1 ::ₘ 1 ::ₘ 0) := by
    norm_num [Krasner.null_iff, nonzeroCount_cons]
  have h2 : (1 : UniversalRing.Extension Krasner) + 1 = 0 := by
    simpa using (UniversalRing.unit Krasner).map_null hp
  have h3 : (1 : UniversalRing.Extension Krasner) + 1 + 1 = 0 := by
    simpa [add_assoc] using (UniversalRing.unit Krasner).map_null ht
  rw [h2, zero_add] at h3
  exact h3

theorem krasner_unit_not_injective : ¬ Function.Injective (UniversalRing.unit Krasner) := by
  intro h
  have he : UniversalRing.unit Krasner 1 = UniversalRing.unit Krasner 0 := by
    rw [Hom.map_one, Hom.map_zero]
    exact krasner_universalRing_one_eq_zero
  exact one_ne_zero (h he)
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open PointedMonoidSemiring

theorem generator_product_mod_six : generator (ZMod 6) 2 * generator (ZMod 6) 3 = 0 := by
  rw [← map_mul]
  have h : (2 : ZMod 6) * 3 = 0 := by decide
  rw [h, map_zero]

theorem generator_two_ne_zero_mod_six : generator (ZMod 6) 2 ≠ 0 := by
  intro h
  have he : generator (ZMod 6) 2 = generator (ZMod 6) 0 := by simpa using h
  exact (by decide : (2 : ZMod 6) ≠ 0) (generator_injective (ZMod 6) he)

example : (1 : Free (ZMod 1)) = 0 := by
  have h : generator (ZMod 1) 1 = generator (ZMod 1) 0 := congrArg _ (Subsingleton.elim _ _)
  simpa using h

/-- A pointed map can kill a nonzero coefficient; free extension erases its image. -/
theorem generator_two_killed_mod_two : map (Int.castRingHom (ZMod 2)).toMonoidWithZeroHom (generator ℤ 2) = 0 := by
  rw [map_generator]
  change generator (ZMod 2) (2 : ZMod 2) = 0
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, map_zero]

example : normalForm ℤ (ofMultiset ℤ (0 ::ₘ 2 ::ₘ 2 ::ₘ 0)) = 2 ::ₘ 2 ::ₘ 0 := by
  rw [normalForm_ofMultiset]
  norm_num

example (f : ℤ →*₀ ℚ) : homEquiv (B := ℤ) (S := ℚ) (lift f) = f :=
  homEquiv.apply_symm_apply f

example (g : Free ℤ →+* ℚ) : lift (homEquiv g) = g := homEquiv.symm_apply_apply g
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid Applications.Matroid.Coefficients PointedMonoidSemiring

/-- The usual order is a valid blueprint order but does not give unique weak inverses. -/
def naturalBlueprint : OrderedBlueprint where
  Coeff := ℕ
  Ambient := ℕ
  coeffComm := inferInstance
  ambientComm := inferInstance
  order := inferInstance
  ι := MonoidWithZeroHom.id ℕ
  injective := Function.injective_id
  generates x := ⟨{x},by simp⟩
  add_mono h c := Nat.add_le_add_right h c
  mul_mono h c := Nat.mul_le_mul_left c h

 theorem naturalBlueprint_not_unique : ¬ OrderedBlueprint.UniqueWeakInverses naturalBlueprint := by
  intro h
  obtain ⟨b,_,hu⟩ := @OrderedBlueprint.UniqueWeakInverses.unique_partner naturalBlueprint h 0
  have h0 : (0 : ℕ) = b := hu 0 (by change (0 : ℕ) ≤ 0+0; exact Nat.zero_le _)
  have h1 : (1 : ℕ) = b := hu 1 (by change (0 : ℕ) ≤ 0+1; exact Nat.zero_le _)
  exact Nat.zero_ne_one (h0.trans h1.symm)

/-- Even a positive ordered-blueprint map sending both signs to one does not
force unique weak inverses in its target. -/
noncomputable def signedToNatural : OrderedBlueprint.Hom (OrderedBlueprint.positive ℤ) naturalBlueprint where
  coeff := Int.natAbsHom
  ambient := PointedMonoidSemiring.lift Int.natAbsHom
  commutes b := lift_generator _ b
  monotone := fun {x y : Free ℤ} h => by
    rcases h with ⟨n,_,rfl⟩
    change PointedMonoidSemiring.lift Int.natAbsHom x ≤ PointedMonoidSemiring.lift Int.natAbsHom (x+n)
    rw [map_add]
    exact Nat.le_add_right _ _

example : signedToNatural.coeff (-1 : ℤ) = 1 := rfl

example (f : Hom ℤ ℚ) :
    OrderedBlueprint.positiveHomEquiv (OrderedBlueprint.positiveMap f) = f :=
  OrderedBlueprint.positiveHomEquiv.apply_symm_apply f

example (f : OrderedBlueprint.Hom (OrderedBlueprint.positive ℤ) (OrderedBlueprint.algebraic ℚ)) :
    OrderedBlueprint.extend (OrderedBlueprint.restrict f) = f := OrderedBlueprint.extend_restrict f

example : (OrderedBlueprint.recover ℤ).comp (OrderedBlueprint.embedRecovered ℤ) = Hom.id ℤ :=
  OrderedBlueprint.recover_embedRecovered ℤ

example {n : ℕ} {E : Type*} (p : PluckerCoordinates ℚ E (n+1))
    (x : Fin (n+2) → E) (y : Fin n → E) :
    NullFamily (p.relationTerms x y) ↔
      @LE.le (OrderedBlueprint.positive ℚ).Ambient (OrderedBlueprint.positive ℚ).order.toLE 0
        (ofMultiset ℚ (Finset.univ.val.map (p.relationTerms x y))) :=
  OrderedBlueprint.positive_family_iff _

example : @LE.le (OrderedBlueprint.positive ℚ).Ambient (OrderedBlueprint.positive ℚ).order.toLE 0
    (ofMultiset ℚ (Finset.univ.val.map (fun _ : Fin 5 => (0 : ℚ)))) :=
  (OrderedBlueprint.positive_family_iff _).mp nullFamily_zero

/-- Positive free presentations retain additive information that a ring presentation imposes. -/
theorem opposite_formal_sum_ne_zero : generator ℤ 1 + generator ℤ (-1) ≠ 0 := by
  intro h
  have he := congrArg (normalForm ℤ) h
  simp [normalForm_generator] at he

example : PointedMonoidSemiring.lift (MonoidWithZeroHom.id ℤ)
    (generator ℤ 1 + generator ℤ (-1)) = 0 := by simp

example (x : OrderedBlueprint.RingExtension.Extension (OrderedBlueprint.positive ℤ)) :
    (OrderedBlueprint.RingExtension.positiveRingEquiv ℤ).symm
      (OrderedBlueprint.RingExtension.positiveRingEquiv ℤ x) = x :=
  (OrderedBlueprint.RingExtension.positiveRingEquiv ℤ).symm_apply_apply x

example (f : Hom ℤ ℚ) :
    (OrderedBlueprint.RingExtension.positiveRingEquiv ℚ).toRingHom.comp
      (OrderedBlueprint.RingExtension.map (OrderedBlueprint.positiveMap f)) =
      (UniversalRing.map f).comp (OrderedBlueprint.RingExtension.positiveRingEquiv ℤ).toRingHom :=
  OrderedBlueprint.RingExtension.positiveRingEquiv_natural f
end Examples.MatroidCoefficients

namespace Examples.MatroidCoefficients
open Applications.Matroid.Coefficients

/-- The initial tract's two signs collapse in characteristic two. -/
theorem initial_signs_collapse_mod_two : InitialTract.hom (F := ZMod 2) InitialTract.epsilon = 1 := by
  rw [InitialTract.hom_epsilon, field_epsilon]
  decide

theorem initial_tract_signs_distinct : InitialTract.epsilon ≠ (1 : InitialTract.Carrier) := by
  intro h
  have := congrArg InitialTract.evaluation h
  norm_num at this

example (f : Hom InitialTract.Carrier ℚ) : f = InitialTract.hom :=
  InitialTract.hom_unique f

example (f : Hom ℚ ℚ) :
    f.comp (InitialTract.hom (F := ℚ)) = InitialTract.hom (F := ℚ) :=
  InitialTract.hom_natural f

/-- Band initiality includes rings with zero divisors and the trivial ring. -/
example (f : Hom InitialBand.Carrier (ZMod 6)) : f = InitialBand.hom :=
  InitialBand.hom_unique f
example (f : Hom InitialBand.Carrier (ZMod 1)) : f = InitialBand.hom :=
  InitialBand.hom_unique f

example (f : Hom ℤ (ZMod 2)) :
    f.comp (InitialBand.hom (B := ℤ)) = InitialBand.hom (B := ZMod 2) :=
  InitialBand.hom_natural f

example (s : Multiset InitialTract.Carrier) :
    IsNull (s.map InitialBand.fromTractMonoid) ↔
      SignedNull.Closure InitialTract.epsilon s := InitialBand.null_map_iff s

/-- The pair-only tract does not inherit the additive completion's null sums. -/
theorem two_pairs_not_null_in_tract : ¬ IsNull ((1 : InitialTract.Carrier) ::ₘ InitialTract.epsilon ::ₘ
    1 ::ₘ InitialTract.epsilon ::ₘ 0) := by
  intro h
  have := SignedPairNull.nonzeroCount_le_two h
  simp [nonzeroCount_cons] at this

theorem two_pairs_null_in_band : IsNull ((1 : InitialBand.Carrier) ::ₘ InitialBand.epsilon ::ₘ
    1 ::ₘ InitialBand.epsilon ::ₘ 0) := by
  have h := Band.add (Band.null_pair (1 : InitialBand.Carrier)) (Band.null_pair 1)
  simpa only [FreeBand.negative_one, Multiset.cons_add, Multiset.zero_add,
    Multiset.cons_swap] using h

open FusionCounterexample in
theorem fusion_strictly_extends_nullity : FusionClosure (positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0) ∧
    ¬ IsNull (positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0) :=
  ⟨four_fusion, four_not_null⟩

open FusionCounterexample in
theorem fusion_signs_distinct : positive ≠ negative := by
  intro h
  exact epsilon_ne_one (coefficient_injective h).symm
end Examples.MatroidCoefficients
