import SquareKit.Internal.DependentJudgments.PathGroupoidSource

/-! Source ordinary path action commutes with arbitrary contextual substitution. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Contextual.OrdinaryActionReindexing
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A C t x y p σ : Expression V}
variable (hC : Ty (Ω := Ω) Γ C)
  (ht : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) t)
  (hx : Tm (Ω := Ω) Γ A x) (hσ : Sub (Ω := Ω) Δ Γ σ)

private def functionType : Equal (Ω := Ω) (subTy (subTy C (weaken Γ A)) (lift Δ A σ))
    (subTy (subTy C σ) (weaken Δ (subTy A σ))) :=
  (hC.subComp hx.family.weaken (hσ.lift hx.family)).transitive
    ((Equal.subTy (.reflexive _) (hσ.liftWeaken hx.family)).transitive
      (hC.subComp hσ (hx.family.substitute hσ).weaken).symmetric)
private def functionTyped : Tm (Ω := Ω) (extend Δ (subTy A σ)) (subTy (subTy C σ) (weaken Δ (subTy A σ)))
    (subTm t (lift Δ A σ)) :=
  (ht.substitute (hσ.lift hx.family)).convert (functionType hC hx hσ)

private def applySub : Equal (Ω := Ω) (subTm (ordinaryApply Γ A x t) σ)
    (ordinaryApply Δ (subTy A σ) (subTm x σ) (subTm t (lift Δ A σ))) :=
  (ht.sectionLift hσ hx).symmetric

private def motiveTypeSub : Equal (Ω := Ω) (subTy (transportMotive Γ A (subTy C (weaken Γ A)) x) (pathSub A x σ))
    (transportMotive Δ (subTy A σ) (subTy (subTy C σ) (weaken Δ (subTy A σ))) (subTm x σ)) :=
  ((hC.substitute hx.family.weaken).transportMotiveSub hx hσ).transitive
    (Equal.subTy (functionType hC hx hσ) (.reflexive _))

private def rightSub : Equal (Ω := Ω) (subTm (subTm t (weaken (extend Γ A) (pathFamily Γ A x))) (pathSub A x σ))
    (subTm (subTm t (lift Δ A σ)) (weaken (extend Δ (subTy A σ)) (pathFamily Δ (subTy A σ) (subTm x σ)))) :=
  (ht.subComp hx.pathProjection (hx.pathSub hσ)).transitive
    ((Equal.subTm (.reflexive _) (hx.pathSubProjection hσ)).transitive
      (ht.subComp (hσ.lift hx.family) (hx.substitute hσ).pathProjection).symmetric)

private def leftSub : Equal (Ω := Ω) (subTm (ordinaryApLeft Γ A x t) (pathSub A x σ))
    (ordinaryApLeft Δ (subTy A σ) (subTm x σ) (subTm t (lift Δ A σ))) := by
  have hu := Tm.ordinaryApply hC ht hx
  have hl := hσ.lift hx.family
  have hp := (hx.substitute hσ).pathProjection
  have inner : Equal (Ω := Ω) (subTm (subTm (ordinaryApply Γ A x t) (weaken Γ A)) (lift Δ A σ))
      (subTm (ordinaryApply Δ (subTy A σ) (subTm x σ) (subTm t (lift Δ A σ))) (weaken Δ (subTy A σ))) :=
    (hu.subComp hx.family.weaken hl).transitive
      ((Equal.subTm (.reflexive _) (hσ.liftWeaken hx.family)).transitive
        ((hu.subComp hσ (hx.family.substitute hσ).weaken).symmetric.transitive
          (Equal.subTm (applySub ht hx hσ) (.reflexive _))))
  exact ((hu.substitute hx.family.weaken).subComp hx.pathProjection (hx.pathSub hσ)).transitive
    ((Equal.subTm (.reflexive _) (hx.pathSubProjection hσ)).transitive
      (((hu.substitute hx.family.weaken).subComp hl hp).symmetric.transitive
        (Equal.subTm inner (.reflexive _))))

private def motiveSub : Equal (Ω := Ω) (subTy (ordinaryApMotive Γ A C x t) (pathSub A x σ))
    (ordinaryApMotive Δ (subTy A σ) (subTy C σ) (subTm x σ) (subTm t (lift Δ A σ))) :=
  ((Tm.ordinaryApLeft hC ht hx).identitySub (ht.substitute hx.pathProjection) (hx.pathSub hσ)).transitive
    (Equal.identity (motiveTypeSub hC hx hσ) (leftSub hC ht hx hσ) (rightSub ht hx hσ))

private def branchSub : Equal (Ω := Ω) (subTm (ordinaryApBranch Γ A C x t) σ)
    (ordinaryApBranch Δ (subTy A σ) (subTy C σ) (subTm x σ) (subTm t (lift Δ A σ))) :=
  ((Tm.ordinaryApply hC ht hx).reflSub hσ).transitive
    (Equal.reflexivity (.reflexive _) (applySub ht hx hσ))

private def sectionSub : Equal (Ω := Ω)
    (subTm (basedJ A x (ordinaryApMotive Γ A C x t) (ordinaryApBranch Γ A C x t)) (pathSub A x σ))
    (basedJ (subTy A σ) (subTm x σ)
      (ordinaryApMotive Δ (subTy A σ) (subTy C σ) (subTm x σ) (subTm t (lift Δ A σ)))
      (ordinaryApBranch Δ (subTy A σ) (subTy C σ) (subTm x σ) (subTm t (lift Δ A σ)))) :=
  (hx.basedJSub (Tm.ordinaryApMotive hC ht hx) (Tm.ordinaryApBranch hC ht hx) hσ).transitive
    (Equal.j (.reflexive _) (.reflexive _) (.reflexive _) (motiveSub hC ht hx hσ) (branchSub hC ht hx hσ))

variable (hy : Tm (Ω := Ω) Γ A y) (hp : Tm (Ω := Ω) Γ (identity A x y) p)
def ordinaryApSub : Equal (Ω := Ω) (subTm (ordinaryAp Γ A C x y p t) σ)
    (ordinaryAp Δ (subTy A σ) (subTy C σ) (subTm x σ) (subTm y σ) (subTm p σ) (subTm t (lift Δ A σ))) := by
  have hj := hx.basedJ (Tm.ordinaryApMotive hC ht hx) (Tm.ordinaryApBranch hC ht hx)
  have hend := (hx.substitute hσ).endpoint (hy.substitute hσ) ((hp.substitute hσ).convert (hx.identitySub hy hσ))
  exact ((hj.subComp (hx.endpoint hy hp) hσ).transitive
    (Equal.subTm (.reflexive _) (hx.pathSubEndpoint hy hp hσ).symmetric)).transitive
      ((hj.subComp (hx.pathSub hσ) hend).symmetric.transitive
        (Equal.subTm (sectionSub hC ht hx hσ) (.reflexive _)))

/-- The common reflexive value is computed by source J beta, independently of path uniqueness. -/
def ordinaryApReflSub : Equal (Ω := Ω) (subTm (ordinaryAp Γ A C x x (reflexivity A x) t) σ)
    (reflexivity (subTy C σ) (ordinaryApply Δ (subTy A σ) (subTm x σ) (subTm t (lift Δ A σ)))) :=
  (Equal.subTm (PathGroupoid.ordinaryApRefl hC ht hx) (.reflexive _)).transitive
    (((Tm.ordinaryApply hC ht hx).reflSub hσ).transitive
      (Equal.reflexivity (.reflexive _) (applySub ht hx hσ)))

end SquareKit.Internal.DependentJudgments.Contextual.OrdinaryActionReindexing
