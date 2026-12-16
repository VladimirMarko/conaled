import Root

namespace Candidate
open SquareKit SquareKit.Internal.DependentJudgments.Contextual
open SquareKit.Internal.DependentJudgments.Contextual.Reference
noncomputable section
variable {V : Type} {Ξ : List (Declaration V)}
variable {Γ A B x y z p q r s t u P d : Expression V}

def v (hB : Derives Ξ (.has (.ty (extend Γ A)) B))
    (hx : Derives Ξ (.has (.tm Γ A) x)) (hy : Derives Ξ (.has (.tm Γ A) y))
    (hz : Derives Ξ (.has (.tm Γ A) z))
    (hp : Derives Ξ (.has (.tm Γ (identity A x y)) p))
    (hq : Derives Ξ (.has (.tm Γ (identity A y z)) q))
    (hu : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A x))) u)) :=
  hB.transport hy hz hq (hB.transport hx hy hp hu)

def goal (hB : Derives Ξ (.has (.ty (extend Γ A)) B))
    (hx : Derives Ξ (.has (.tm Γ A) x)) (hy : Derives Ξ (.has (.tm Γ A) y))
    (hz : Derives Ξ (.has (.tm Γ A) z))
    (hp : Derives Ξ (.has (.tm Γ (identity A x y)) p))
    (hq : Derives Ξ (.has (.tm Γ (identity A y z)) q))
    (hr : Derives Ξ (.has (.tm Γ (identity A z x)) r))
    (hs : Derives Ξ (.has (.tm Γ (identity A y y)) s))
    (ht : Derives Ξ (.has (.tm Γ (identity A y y)) t))
    (hu : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A x))) u)) :=
  hB.transport hz hx hr
    (v hB hy hy hz ht hq
      (hB.transport hy hy hs
        (v hB hy hy hy ht hs
          (hB.transport hy hy ht
            (v hB hx hy hy hp hs hu)))))
end
end Candidate
