import SquareKit.ProgramObservation
import SquareKit.ProgramEvidence

/-! Positive semantic analyses, their finite evidence, and discriminating controls. -/
namespace Examples.ProgramObservation
open Realizability Realizability.TrackedRecursion
open Nat.Partrec (Code)
open Assembly

/-- Nowhere-defined computations are part of the observation domain. -/
def nowhere : Computation := ⟨fun _ => Part.none, Nat.Partrec.none⟩

theorem empty_information (c : Code) : finiteApprox c 0 = nowhere := by
  apply Subtype.ext
  funext x
  simp [finiteApprox, Code.evaln, nowhere]

/-- Accepting empty evidence forces acceptance of every computation. -/
theorem empty_evidence_accepts_everything {P : Computation → Prop}
    (hP : Admissible computationAssembly P) (h : P nowhere) (p : Computation) : P p := by
  apply admissible_mono hP h
  intro x y hy
  simp [nowhere] at hy

/-- The effective characterization supplies a recognizer implemented by evidence search. -/
theorem zero_return_from_evidence : ∃ a : Code, ∀ c : Code,
    (recognizeEvidence a c).Dom ↔ 0 ∈ c.eval 0 := by
  obtain ⟨a, ha⟩ := (admissible_iff_effective_finite_evidence _).mp (returns_admissible 0 0)
  exact ⟨a, fun c => (recognizeEvidence_dom a c).trans (ha (represented c)).symm⟩

/-- One evidence recognizer accepts zero and rejects a different returned value. -/
theorem zero_return_controls : ∃ a : Code,
    (recognizeEvidence a (Code.const 0)).Dom ∧
    ¬ (recognizeEvidence a (Code.const 1)).Dom := by
  obtain ⟨a, ha⟩ := zero_return_from_evidence
  exact ⟨a, (ha _).mpr (by simp), fun h => by simpa using (ha _).mp h⟩

/-- Divergence is rejected by the positive semidecision contract. -/
theorem nowhere_has_no_zero_return : ¬ (0 ∈ nowhere.val 0) := by simp [nowhere]

/-- Negative information about divergence cannot form a saturated semidecision. -/
theorem absence_not_admissible :
    ¬ Admissible computationAssembly (fun p => ¬ (p.val 0).Dom) := by
  intro h
  have hbad := empty_evidence_accepts_everything h (by simp [nowhere]) (constant 0)
  simp at hbad

/-- The finite-witness result excludes even semidecision of totality. -/
theorem totality_not_admissible :
    ¬ Admissible computationAssembly (fun p => ∀ x, (p.val x).Dom) := by
  intro h
  obtain ⟨c, s, ht, _⟩ := admissible_finite_witness h (p := constant 0) (by simp)
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp (ht s)
  exact Nat.lt_irrefl s (finiteApprox_bound c s s y hy)

/-- Constant two followed by successor returns three, fixing composition order. -/
theorem pipeline_returns_three :
    3 ∈ (compose (constant 2) (represented Code.succ)).val 0 := by
  apply (compose_mem _ _ _ _).mpr
  exact ⟨2, by simp, by change 3 ∈ Part.some 3; simp⟩

/-- That output is justified by finite information from both programs. -/
theorem pipeline_finite_evidence : ∃ a s b t,
    GraphBelow (finiteApprox a s) (constant 2) ∧
    GraphBelow (finiteApprox b t) (represented Code.succ) ∧
    3 ∈ (compose (finiteApprox a s) (finiteApprox b t)).val 0 :=
  (composition_finite_evidence _ _ _ _).mp pipeline_returns_three

/-- Downstream output analysis has an effective finite-evidence analysis upstream. -/
theorem pipeline_upstream_evidence : ∃ a : Code, ∀ p : Computation,
    3 ∈ (compose p (represented Code.succ)).val 0 ↔
      ∃ n, (a.eval n).Dom ∧ GraphBelow (evidence n) p :=
  postcompose_effective_evidence (returns_admissible 0 3) Code.succ

/-- The positive analysis cannot be completed to a total semantic Boolean decision. -/
theorem zero_return_has_no_total_analyzer :
    ¬∃ h : Hom computationAssembly (encoded Bool), ∀ p, h.toFun p = true ↔ 0 ∈ p.val 0 :=
  no_zero_return_analyzer

/-- The syntax-based total controls retain the actual code as input. -/
theorem controls_are_admitted :
    (syntaxObserver.toFun Code.zero = true) ∧
    ((boundedEvaluationObserver 1 0).toFun Code.zero = some 0) := by
  change isZeroSyntax Code.zero = true ∧ boundedEvaluation 1 Code.zero 0 = some 0
  simp [isZeroSyntax, boundedEvaluation, Code.evaln]

end Examples.ProgramObservation
