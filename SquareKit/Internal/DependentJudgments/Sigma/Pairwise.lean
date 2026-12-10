import SquareKit.Internal.DependentJudgments.Sigma.PathAuthoring

/-! Typed substitutions into two generic variables, with their coordinate equations. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A σ x y d : Expression V}
abbrev pairwiseDuplicate (Γ A : Expression V) := subTy A (weaken Γ A)
abbrev pairwiseContext (Γ A : Expression V) := extend (extend Γ A) (pairwiseDuplicate Γ A)
abbrev pairwiseBody (Γ A : Expression V) :=
  identity (subTy (pairwiseDuplicate Γ A) (weaken (extend Γ A) (pairwiseDuplicate Γ A)))
    (subTm (generic Γ A) (weaken (extend Γ A) (pairwiseDuplicate Γ A)))
    (generic (extend Γ A) (pairwiseDuplicate Γ A))
abbrev pairwiseMap (Γ A σ x y : Expression V) :=
  pairSub (pairwiseDuplicate Γ A) (pairSub A σ x) y
abbrev pairwiseApply (Γ A σ x y d : Expression V) := subTm d (pairwiseMap Γ A σ x y)

section Pairwise
variable (hA : Ty (Ω := Ω) Γ A) (hs : Sub (Ω := Ω) Δ Γ σ)
  (hx : Tm (Ω := Ω) Δ (subTy A σ) x) (hy : Tm (Ω := Ω) Δ (subTy A σ) y)

def pairwiseDuplicateDerivation : Ty (Ω := Ω) (extend Γ A) (pairwiseDuplicate Γ A) :=
  hA.substitute hA.weaken

private def pairwiseSecondType : Equal (Ω := Ω) (subTy (pairwiseDuplicate Γ A) (pairSub A σ x)) (subTy A σ) :=
  (hA.subComp hA.weaken (Sub.pair hA hs hx)).transitive
    (Equal.subTy (.reflexive _) (hA.weakenPair hs hx))

private def pairwiseSecond : Tm (Ω := Ω) Δ (subTy (pairwiseDuplicate Γ A) (pairSub A σ x)) y :=
  hy.convert (pairwiseSecondType hA hs hx).symmetric

def pairwiseMapDerivation : Sub (Ω := Ω) Δ (pairwiseContext Γ A) (pairwiseMap Γ A σ x y) :=
  Sub.pair (pairwiseDuplicateDerivation hA) (Sub.pair hA hs hx) (pairwiseSecond hA hs hx hy)

def pairwiseMapFirst : Equal (Ω := Ω)
    (comp (weaken (extend Γ A) (pairwiseDuplicate Γ A)) (pairwiseMap Γ A σ x y)) (pairSub A σ x) :=
  (pairwiseDuplicateDerivation hA).weakenPair (Sub.pair hA hs hx) (pairwiseSecond hA hs hx hy)

def pairwiseLeftValue : Equal (Ω := Ω)
    (subTm (subTm (generic Γ A) (weaken (extend Γ A) (pairwiseDuplicate Γ A)))
      (pairwiseMap Γ A σ x y)) x :=
  (hA.generic.subComp (pairwiseDuplicateDerivation hA).weaken (pairwiseMapDerivation hA hs hx hy)).transitive
    ((Equal.subTm (.reflexive _) (pairwiseMapFirst hA hs hx hy)).transitive (hA.variablePair hs hx))

def pairwiseRightValue : Equal (Ω := Ω)
    (subTm (generic (extend Γ A) (pairwiseDuplicate Γ A)) (pairwiseMap Γ A σ x y)) y :=
  (pairwiseDuplicateDerivation hA).variablePair (Sub.pair hA hs hx) (pairwiseSecond hA hs hx hy)

private def pairwiseValueType : Equal (Ω := Ω)
    (subTy (subTy (pairwiseDuplicate Γ A) (weaken (extend Γ A) (pairwiseDuplicate Γ A)))
      (pairwiseMap Γ A σ x y)) (subTy A σ) :=
  ((pairwiseDuplicateDerivation hA).subComp (pairwiseDuplicateDerivation hA).weaken
    (pairwiseMapDerivation hA hs hx hy)).transitive
    ((Equal.subTy (.reflexive _) (pairwiseMapFirst hA hs hx hy)).transitive (pairwiseSecondType hA hs hx))

def pairwiseBodySub : Equal (Ω := Ω) (subTy (pairwiseBody Γ A) (pairwiseMap Γ A σ x y))
    (identity (subTy A σ) x y) :=
  ((hA.generic.substitute (pairwiseDuplicateDerivation hA).weaken).identitySub
    (pairwiseDuplicateDerivation hA).generic (pairwiseMapDerivation hA hs hx hy)).transitive
    (Equal.identity (pairwiseValueType hA hs hx hy) (pairwiseLeftValue hA hs hx hy) (pairwiseRightValue hA hs hx hy))

def Tm.pairwiseApply (hd : Tm (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) d) :
    Tm (Ω := Ω) Δ (Sigma.identity (subTy A σ) x y) (Sigma.pairwiseApply Γ A σ x y d) :=
  (hd.substitute (pairwiseMapDerivation hA hs hx hy)).convert (pairwiseBodySub hA hs hx hy)
end Pairwise
end SquareKit.Internal.DependentJudgments.Sigma
