import Examples.SmoothOpenDecode
import SquareKit.Internal.Cubical.SmoothInstanceTarget

/-! Change the type in both applications of the named induction.
The second application carries the composite datum of encode-box-path. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothInstanceChange
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (D : N.Decoder E)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} (s : K ⟶ F.codes)

theorem box_small (N : PathCode F) : SmallFibers.{u+1,u} N.marked.boxPaths.display :=
  N.marked.box_small (SmallFibers.pull N.small N.h)

theorem recovery_small :
    SmallFibers.{u+1,u} (AtType.recover_along D.based.laws D.recovery.branch).display :=
  AtType.path_small (AtType.recover_along D.based.laws D.recovery.branch) N.code.innerCode.small

theorem at_type :
    AtType.AtName (small := box_small N) D.branch s ∧
    AtType.AtName (small := recovery_small D) D.recovery.crisp.term s :=
  ⟨AtType.at_name (small := box_small N) D.branch s,
    AtType.at_name (small := recovery_small D) D.recovery.crisp.term s⟩

theorem two_flats :
    let A := (SmoothOpenCode.A.flat.flat).eval F (fun _ => s)
    AtType.AtName (small := box_small N) D.branch A ∧
    AtType.AtName (small := recovery_small D) D.recovery.crisp.term A :=
  at_type D _

end Examples.SmoothInstanceChange
