import SquareKit.Internal.DependentJudgments.Sigma.Contractibility

/-! Uniform proposition witnesses for identities and map-fiber constraints. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.HigherIdentity
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open SquareKit.Internal.DependentJudgments.Sigma
variable {V : Type} {Ω : List (Sigma.Judgment V)}
variable {Γ Δ A x y d σ : Sigma.Expression V}
def pullOpen (hA : Ty (Ω := Ω) Γ A) (hs : Sub (Ω := Ω) Δ Γ σ)
    (hd : Tm (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) d) :
    Σ t, Tm (Ω := Ω) (pairwiseContext Δ (subTy A σ)) (pairwiseBody Δ (subTy A σ)) t := by
  have hB := hA.substitute hs
  have hb := InjectiveFiber.genericBaseSub hB
  have hfirst := (InjectiveFiber.genericFirstTerm hB).convert (hA.subComp hs hb)
  have hsecond := (InjectiveFiber.genericSecondTerm hB).convert (hA.subComp hs hb)
  have path := Tm.pairwiseApply hA (hs.comp hb) hfirst hsecond hd
  have eqn := (hA.subComp hs hb).symmetric.transitive
    (hB.subComp hB.weaken (pairwiseDuplicateDerivation hB).weaken).symmetric
  exact ⟨_, path.convert (Equal.identity eqn (.reflexive _) (.reflexive _))⟩

def identityOpen (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hd : Tm (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) d) :
    Σ t, Tm (Ω := Ω) (pairwiseContext Γ (Sigma.identity A x y))
      (pairwiseBody Γ (Sigma.identity A x y)) t := by
  have hP := hx.identity hy
  have hb := InjectiveFiber.genericBaseSub hP
  have hxp := hx.substitute hb
  have hyp := hy.substitute hb
  obtain ⟨d', hd'⟩ := pullOpen hx.family hb hd
  have hp := (InjectiveFiber.genericFirstTerm hP).convert (hx.identitySub hy hb)
  have hq := (InjectiveFiber.genericSecondTerm hP).convert (hx.identitySub hy hb)
  have uniq := Sigma.Contractibility.identityUniqueness hxp hd' hyp hp hq
  have eqn := (hx.identitySub hy hb).symmetric.transitive
    (hP.subComp hP.weaken (pairwiseDuplicateDerivation hP).weaken).symmetric
  exact ⟨_, uniq.convert (Equal.identity eqn (.reflexive _) (.reflexive _))⟩

/-- The actual equality component of a map fiber, in its generic-domain context. -/
def graphSecondOpen {Q e p : Sigma.Expression V}
    (hQ : Ty (Ω := Ω) Γ Q) (hP : Ty (Ω := Ω) Γ A)
    (he : Tm (Ω := Ω) (Sigma.extend Γ Q) (Sigma.subTy A (Sigma.weaken Γ Q)) e)
    (hp : Tm (Ω := Ω) Γ A p)
    (hd : Tm (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) d) :
    Σ t, Tm (Ω := Ω)
      (pairwiseContext (Sigma.extend Γ Q)
        (Sigma.identity (Sigma.subTy A (Sigma.weaken Γ Q)) e (Sigma.subTm p (Sigma.weaken Γ Q))))
      (pairwiseBody (Sigma.extend Γ Q)
        (Sigma.identity (Sigma.subTy A (Sigma.weaken Γ Q)) e (Sigma.subTm p (Sigma.weaken Γ Q)))) t := by
  obtain ⟨d',hd'⟩ := pullOpen hP hQ.weaken hd
  exact identityOpen he (hp.substitute hQ.weaken) hd'

end SquareKit.Internal.DependentJudgments.Sigma.HigherIdentity
