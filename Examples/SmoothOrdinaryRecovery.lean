import Examples.SmoothOpenDecode
import SquareKit.Internal.Cubical.SmoothOrdinaryRecovery

/-! Test the induction at the generic ordinary pair and read its
computation at a free ordinary first endpoint. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothOrdinaryRecovery
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Mixed Flat Recenter SmoothOpenCode PathCode
universe u

theorem actual :
    ∃ (N : PathCode flatCodes.{u}) (E : N.InductionAt) (D : N.Decoder E),
      N.Induces Types.own E ∧ Nonempty (OrdinaryRecovery D) := by
  obtain ⟨N, E, _, h, ⟨D⟩⟩ := SmoothOpenDecode.actual.{u}
  exact ⟨N, E, D, h, ordinary_recovery D⟩

variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {D : N.Decoder E} (R : OrdinaryRecovery D)

theorem center :
    ∃ z : args F ⟶ EquivalenceSpace.total N.code.outerCode.display (pairPaths F.family),
      EquivalenceSpace.Represents N.code.outerCode.display (pairPaths F.family) (𝟙 _) z
        N.code.outerCode.display (pairPaths F.family) D.decode (𝟙 _) (𝟙 _) ∧
      EquivalenceSpace.ReadsCenter z D.laws.inv ((motive D).line (R.induction.lift.atEnd true)) ∧
      D.laws.inv = (encodeLine D).atEnd true ∧
      R.laws.left = D.laws.left := by
  obtain ⟨z, h, w⟩ := R.equivalence
  exact ⟨z, h, w, D.encode, R.left⟩

variable {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (U : Unit → (K ⟶ F.codes)) (η : Env F ρ U start)

theorem at_variable :
    let x := endpoint F ρ U η left
    let L := R.induction.beta.reindex x
    L.Above (motive D).display (Line.const (x ≫ R.point)) ∧
    (motive D).line (L.atEnd false) = R.laws.right.reindex (x ≫ R.point) ∧
    (motive D).line (L.atEnd true) = R.base.path.reindex x ∧
    R.base.square.atEnd false = ((reversedAt D R.point).post D.decode).traceMap ∧
    R.base.square.atEnd true = R.decodeRefl.reverse.traceMap := by
  obtain ⟨o, a, b⟩ := R.at_refl (endpoint F ρ U η left)
  exact ⟨o, a, b, R.base.left, R.base.right⟩

end Examples.SmoothOrdinaryRecovery
