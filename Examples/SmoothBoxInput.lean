import Examples.SmoothMotiveInduction
import SquareKit.Internal.Cubical.SmoothBoxInputEncode

/-! Supply the second endpoint and then reflexivity. Use both
inductions at the same decoder and compare their restricted outputs. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothBoxInput
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical BoxInput

def generic : Input Unit Unit := ⟨.var (), .var ()⟩

def endpointStep : Assignment Unit Unit Empty Unit := ⟨fun _ => .second, .var⟩

def loopStep : Assignment Empty Unit Empty Empty := ⟨(fun i => nomatch i), fun _ => .refl⟩

theorem supplied :
    (generic.subst endpointStep).subst loopStep = generic.subst (endpointStep.paste loopStep) ∧
    generic.subst (endpointStep.paste loopStep) = boxPath Empty Empty :=
  ⟨generic.paste endpointStep loopStep, rfl⟩

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} (E : N.InductionAt)

def empty (N : PathCode F) : Valuation N Empty Empty :=
  ⟨(fun i => nomatch i), (fun j => nomatch j), (fun i => nomatch i), fun j => nomatch j⟩

abbrev original (N : PathCode F) := act endpointStep (act loopStep (empty N))

theorem stages : original N = act (endpointStep.paste loopStep) (empty N) :=
  act_paste endpointStep loopStep (empty N)

theorem specialize :
    ∃ (G : Run E (original N) generic) (S : Run E (empty N) (boxPath Empty Empty)),
      G.value = S.value ∧ G.beta = S.beta ∧ line G = line S ∧ square G = square S ∧
      (line S).atEnd false = projection N ≫ first N ∧ (line S).atEnd true = second N ∧
      (square S).reindex (Vertical.insert _ true) = Line.const (first N) := by
  rw [stages]
  obtain ⟨G⟩ := run E (act (endpointStep.paste loopStep) (empty N)) generic
  obtain ⟨S⟩ := run E (empty N) (boxPath Empty Empty)
  obtain ⟨a, b⟩ := (run_subst (endpointStep.paste loopStep) (empty N) generic S G).2.2.2
  obtain ⟨c, d⟩ := square_subst (endpointStep.paste loopStep) (empty N) generic S G
  exact ⟨G, S, a.symm, b.symm, c.symm, d.symm, line_left S, line_right S,
    (compute S).2.trans (refl_line N)⟩

variable {E} (D : N.Decoder E)

theorem two_applications :
    let s := SmoothMotiveInduction.final D
    let a := Motive.recovery SmoothMotiveInduction.closed
    ∃ (S : Run E (empty N) (boxPath Empty Empty))
      (J : Motive.Run s a D.recovery.leftBase.path)
      (C : PathComposite N.code.innerCode.display (Datum.base N)
        (S.beta.post (encode D)) (D.based.transport.reindex (BoxInput.refl N)).reverse),
      Motive.eval s a.left = S.value ≫ encode D ∧
      C.square = D.recovery.leftBase.square ∧
      (Motive.betaSquare s a J).reindex (Vertical.insert _ true) = C.path ∧
      Motive.value s a J = D.recovery.crisp.line := by
  intro s a
  obtain ⟨_, S, _⟩ := specialize E
  obtain ⟨C, h, k⟩ := BoxInput.composite D S
  obtain ⟨_, ⟨J⟩⟩ := Motive.recover s
  refine ⟨S, J, C, (encoded D S s).1.symm, h, (Motive.computation _ _ J).2.trans k.symm, ?_⟩
  rw [Motive.same_recovery s J]
  rfl

variable {K : SquareKit.Cubical.Presheaf.Context.{u+1}} (a : PathTerm.Arguments N K)

theorem at_arguments (S : Run E (empty N) (boxPath Empty Empty)) :
    delta a.path ≫ S.value = a.boxPath D ∧ S.beta.reindex (delta a.left) = a.boxBeta D ∧
    (S.beta.reindex (delta a.left)).post (encode D) =
      (Datum.diagonal D).mapped.reindex (delta a.left) := by
  obtain ⟨v, t⟩ := (same_branch D S).2.2.2
  exact ⟨congrArg (delta a.path ≫ ·) v, congrArg (fun L => Line.reindex L (delta a.left)) t,
    congrArg (fun L => Line.reindex L (delta a.left)) (encoded D S (SmoothMotiveInduction.final D)).2⟩

end Examples.SmoothBoxInput
