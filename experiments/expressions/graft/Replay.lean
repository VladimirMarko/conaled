import SquareKit.DependentCertificateEnvironments

namespace SquareKit.DependentPairJudgments.CertificateEnvironment
open DependentTheoryMaps DependentPairPresentations TypedSubstitution

variable {S : Signature} {R : Rules.{1,1} (Judgment S)}
  {I : Type} {premise : I → Judgment S}

abbrev Closed (R : Rules.{1,1} (Judgment S)) := Derivation R (fun _ => Empty)

def embed {j : Judgment S} (d : Closed R j) : MetavariableCertificate R premise j :=
  replay (fun _ e => Empty.elim e) d

def ofTyped {Γ : Context S V} {Δ : Context S W} {σ : V → Expr S W}
    (t : Typed (R := R) (H := fun _ => Empty) Γ Δ σ) :
    Env (R := R) (premise := premise) Γ Δ σ :=
  ⟨embed t.context, fun v => embed (t.component v)⟩

end SquareKit.DependentPairJudgments.CertificateEnvironment
