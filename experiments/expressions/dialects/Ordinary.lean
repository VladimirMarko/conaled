import Root

namespace Baseline
open SquareKit SquareKit.Internal.DependentJudgments.Contextual
open SquareKit.Internal.DependentJudgments.Contextual.Reference
noncomputable section
variable {V : Type} {Ξ : List (Declaration V)}
variable {Γ A B x y z p q r u P d : Expression V}

def keep (hx : Derives Ξ (.has (.tm Γ A) x)) := hx

def J (hx : Derives Ξ (.has (.tm Γ A) x))
    (hP : Derives Ξ (.has (.ty (path A x)) P))
    (hd : Derives Ξ (.has (.tm Γ (subTy P (root A x))) d)) :=
  hx.basedJ hP hd

def jBeta (hx : Derives Ξ (.has (.tm Γ A) x))
    (hP : Derives Ξ (.has (.ty (path A x)) P))
    (hd : Derives Ξ (.has (.tm Γ (subTy P (root A x))) d)) :=
  Dialect.rootProof hx hP hd (J hx hP hd)

def v (hB : Derives Ξ (.has (.ty (extend Γ A)) B))
    (hx : Derives Ξ (.has (.tm Γ A) x)) (hy : Derives Ξ (.has (.tm Γ A) y))
    (hz : Derives Ξ (.has (.tm Γ A) z))
    (hp : Derives Ξ (.has (.tm Γ (identity A x y)) p))
    (hq : Derives Ξ (.has (.tm Γ (identity A y z)) q))
    (hu : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A x))) u)) :=
  hB.transport hy hz hq (hB.transport hx hy hp hu)

def again (hB : Derives Ξ (.has (.ty (extend Γ A)) B))
    (hx : Derives Ξ (.has (.tm Γ A) x)) (hy : Derives Ξ (.has (.tm Γ A) y))
    (hz : Derives Ξ (.has (.tm Γ A) z))
    (hp : Derives Ξ (.has (.tm Γ (identity A x y)) p))
    (hq : Derives Ξ (.has (.tm Γ (identity A y z)) q))
    (hr : Derives Ξ (.has (.tm Γ (identity A z x)) r))
    (hu : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A x))) u)) :=
  hB.transport hz hx hr (v hB hx hy hz hp hq hu)

def loop (hB : Derives Ξ (.has (.ty (extend Γ A)) B))
    (hx : Derives Ξ (.has (.tm Γ A) x))
    (hp : Derives Ξ (.has (.tm Γ (identity A x x)) p))
    (hq : Derives Ξ (.has (.tm Γ (identity A x x)) q))
    (hu : Derives Ξ (.has (.tm Γ (subTy B (sectionSub Γ A x))) u)) :=
  hB.transport hx hx hq (hB.transport hx hx hp hu)

end
end Baseline
