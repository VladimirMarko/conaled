import Examples.SmoothBoxInput
import Examples.SmoothOpenDecode
import SquareKit.Internal.Cubical.SmoothStagedSubstitution

/-! One staged Family for the box path and its use in recovery.
Supply the two pairs of substitutions at the same named decoder. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothStagedReading
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical SmoothOpenCode
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    (G : E.Stages) (D : N.Decoder E)

section
open BoxInput SmoothBoxInput

theorem box :
    ∃ (W : Run E (original N) generic) (S : Run E (empty N) (boxPath Empty Empty)),
      G.Together (s := N.marked.box_small (SmallFibers.pull N.small N.h)) S
        (s' := N.marked.box_small (SmallFibers.pull N.small N.h)) W ∧
      line S = line W ∧ square S = square W ∧
      ∃ C : PathComposite N.code.innerCode.display (Datum.base N)
        (S.beta.post (encode D)) (D.based.transport.reindex (BoxInput.refl N)).reverse,
        C.square = D.recovery.leftBase.square ∧ C.path = D.recovery.leftBase.path := by
  rw [SmoothBoxInput.stages]
  obtain ⟨W⟩ := run E (act (endpointStep.paste loopStep) (empty N)) generic
  obtain ⟨S⟩ := run E (empty N) (boxPath Empty Empty)
  obtain ⟨h, a, b⟩ := staged G (endpointStep.paste loopStep) (empty N) generic S W
  exact ⟨W, S, h, a, b, composite D S⟩

end

section
open Motive SmoothMotiveInduction

theorem recovery_staged :
    ∃ S : Run (original D) generic D.recovery.leftBase.path,
      Shared (f := supply.paste complete) (s := final D) G S D.recovery.crisp ∧
      value (original D) generic S = value (final D) (recovery closed) D.recovery.crisp ∧
      betaSquare (original D) generic S =
        betaSquare (final D) (recovery closed) D.recovery.crisp ∧
      (betaSquare (original D) generic S).reindex (Vertical.insert _ true) =
        D.recovery.leftBase.path := by
  have d : Datum.Reads (Datum.diagonal D) (original D).lines generic.datum
      D.recovery.leftBase.path := .var Branch.argument
  obtain ⟨S⟩ := run (original D) generic d
  obtain ⟨h, a, b⟩ := staged G (comparison D) S D.recovery.crisp
  exact ⟨S, h, a, b, (computation _ _ S).2⟩

end

theorem actual :
    ∃ (N : PathCode flatCodes.{u}) (E : N.InductionAt),
      Flat.ByElimination N.h N.branch N.code ∧ N.Induces Types.own E ∧
      Nonempty E.Stages ∧ Nonempty (N.Decoder E) := by
  obtain ⟨N, E, W, H, D⟩ := SmoothOpenDecode.actual
  exact ⟨N, E, W, H, PathCode.stages H, D⟩

end Examples.SmoothStagedReading
