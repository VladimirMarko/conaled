import Author

namespace SquareKit.ContextualPacket
open DependentPairJudgments LanguagePacket
open Administrative (fromCertificate pairFG sourceFill targetFill)
open TypedSubstitution (fullProjectionLocal)

variable (p : Plan) (d : Goal p.base) (s : Side)

private theorem filled_before_or_after :
    pairFG.transport (fun _ e => Empty.elim e)
        ((fromCertificate (p.openCall s)).graft
          (sourceFill (req := requirement p.base) (fun _ => d))) =
      (pairFG.transport (Administrative.select (req := requirement p.base))
        (fromCertificate (p.openCall s))).graft
          (targetFill (req := requirement p.base) (fun _ => d)) :=
  Administrative.before_after (req := requirement p.base) (fun _ => d) (p.openCall s)

private theorem forget_instructions :
    Administrative.erase (fullProjectionLocal false _) (fun _ e => Empty.elim e)
      ((fromCertificate (p.openCall s)).graft
        (sourceFill (req := requirement p.base) (fun _ => d))) =
      fill (base := p.base) d (p.openCall s) :=
  Administrative.source_erasure (req := requirement p.base) (fun _ => d) (p.openCall s)

end SquareKit.ContextualPacket
