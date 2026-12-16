import Calls
import SquareKit.DependentPairAdministrativeCompilation

namespace SquareKit.DependentPairJudgments.Administrative
open DependentTheoryMaps DependentPairPresentations TypedSubstitution

abbrev image := Judgment.map projectionToElimination

variable {I : Type} {req : I → Judgment projectionSignature}

def select (j) (h : {i // req i = j}) : {i // image (req i) = image j} :=
  ⟨h.val, congrArg image h.property⟩

variable (solve : ∀ i, Derivation (projectionPresentation false) (fun _ => Empty) (req i))

def sourceFill (j) (h : {i // req i = j}) : Proof (projectionPresentation false) (fun _ => Empty) j :=
  h.property ▸ embed (solve h.val)

def targetFill (j) (h : {i // image (req i) = j}) :
    Proof eliminationPresentation (fun _ => Empty) j :=
  h.property ▸ pairFG.transport (fun _ e => Empty.elim e) (embed (solve h.val))

variable {j} (c : MetavariableCertificate (projectionPresentation false) req j)

theorem before_after :
    pairFG.transport (fun _ e => Empty.elim e) ((fromCertificate c).graft (sourceFill solve)) =
      (pairFG.transport (select (req := req)) (fromCertificate c)).graft (targetFill solve) := by
  apply DependentBranchTheoryMaps.TheoryMap.transport_graft
  rintro _ ⟨i, rfl⟩
  rfl

theorem source_erasure :
    erase (fullProjectionLocal false _) (fun _ e => Empty.elim e)
      ((fromCertificate c).graft (sourceFill solve)) =
    c.graft (fullProjectionLocal false _) (fun _ e => Empty.elim e) solve := by
  unfold sourceFill
  simpa only [erase_embed] using erase_certificate_graft
    (fullProjectionLocal false _) (fun _ e => Empty.elim e) (fun i => embed (solve i)) c

end SquareKit.DependentPairJudgments.Administrative
