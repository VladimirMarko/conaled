import SquareKit.Internal.Cubical.SmoothInstanceGraph
import SquareKit.Internal.Cubical.SmoothPathArguments

/-! Read both induction applications of a named decoder at a
typed path argument. Keep the computation at its first endpoint. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathTerm
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {K : Presheaf.Context.{u+1}} (a : Arguments N K)
    {T U : Ordinary.{u+1}} {q : T ⟶ U} {P : δ ((paths N.t N.ends).obj here) ⟶ U}
    {z : δ (F.total.obj here) ⟶ T} {Q : LocalOperations q} {small : SmallFibers.{u+1,u} q}
    (S : E.Result Q small P z)

theorem Arguments.at_instance :
    S.AtArguments a.name a.left a.path := by
  obtain ⟨x, hx, e, _, H⟩ := AtType.at_name (small := small) S a.name
  exact S.read_fiber a.name a.left a.path a.typed a.start hx e H

variable (D : N.Decoder E)

def Arguments.Both : Prop :=
  D.branch.AtArguments a.name a.left a.path ∧
    D.recovery.crisp.term.AtArguments a.name a.left a.path

theorem Arguments.both : a.Both D :=
  ⟨a.at_instance (small := N.marked.box_small (SmallFibers.pull N.small N.h)) D.branch,
    a.at_instance (small := AtType.path_small
      (AtType.recover_along D.based.laws D.recovery.branch) N.code.innerCode.small)
      D.recovery.crisp.term⟩

abbrev Arguments.boxPath := delta a.path ≫ D.branch.value
abbrev Arguments.boxBeta := D.branch.beta.reindex (delta a.left)
abbrev Arguments.recovery := D.recovery.crisp.line.reindex (delta a.path)
abbrev Arguments.recoveryBeta := D.recovery.crisp.term.beta.reindex (delta a.left)

theorem Arguments.box_refl (p : a.path = a.left ≫ N.marked.reflIndex) :
    (a.boxBeta D).atEnd false = a.boxPath D ∧ (a.boxBeta D).atEnd true = delta a.left ≫ D.base :=
  ⟨(congrArg (delta a.left ≫ ·) D.branch.start).trans
    (congrArg (fun t => delta t ≫ D.branch.value) p.symm),
    congrArg (delta a.left ≫ ·) D.branch.finish⟩

theorem Arguments.recovery_refl (p : a.path = a.left ≫ N.marked.reflIndex) :
    let e := AtType.recover_along D.based.laws D.recovery.branch
    e.line ((a.recoveryBeta D).atEnd false) = a.recovery D ∧
    e.line ((a.recoveryBeta D).atEnd true) = D.recovery.leftBase.path.reindex (delta a.left) := by
  intro e
  obtain ⟨h, k⟩ := D.recovery.crisp.compute
  constructor
  · refine (e.line_pre (D.recovery.crisp.term.beta.atEnd false) (delta a.left)).trans ?_
    exact (congrArg (fun L => Line.reindex L (delta a.left)) h).trans
      (congrArg (fun t => D.recovery.crisp.line.reindex (delta t)) p.symm)
  · exact (e.line_pre (D.recovery.crisp.term.beta.atEnd true) (delta a.left)).trans
      (congrArg (fun L => Line.reindex L (delta a.left)) k)

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathTerm
