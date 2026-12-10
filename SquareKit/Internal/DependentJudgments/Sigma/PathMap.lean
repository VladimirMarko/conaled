import SquareKit.Internal.DependentJudgments.Sigma.FiberNormalization

/-! Ordinary path action at the two generic domain points. The map is derived
from J and has the image-identity family required by the embedding contract. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.PathMap
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {W : Type} {Ξ : List (Sigma.Judgment W)}
variable {G D X Y f s a b p : Sigma.Expression W}

private def applyPulled (hX : Sigma.Ty (Ω := Ξ) G X)
    (hf : Sigma.Tm (Ω := Ξ) (Sigma.extend G X) (Sigma.subTy Y (Sigma.weaken G X)) f)
    (hs : Sigma.Sub (Ω := Ξ) D G s) (hx : Sigma.Tm (Ω := Ξ) D (Sigma.subTy X s) a) :
    Sigma.Equal (Ω := Ξ)
      (Sigma.ordinaryApply D (Sigma.subTy X s) a (Sigma.subTm f (Sigma.lift D X s)))
      (Sigma.InjectiveFiber.applyAt X f s a) :=
  (hf.subComp (Sigma.InjectiveFiber.liftSub hX hs) hx.section).transitive
    (Sigma.Equal.subTm (.reflexive _) (Sigma.InjectiveFiber.liftSection hX hs hx))

abbrev context (G X : Sigma.Expression W) := Sigma.extend (Sigma.pairwiseContext G X) (Sigma.pairwiseBody G X)
abbrev base (G X : Sigma.Expression W) := Sigma.comp (Sigma.InjectiveFiber.genericBase G X)
  (Sigma.weaken (Sigma.pairwiseContext G X) (Sigma.pairwiseBody G X))
abbrev action (G X Y f : Sigma.Expression W) :=
  Sigma.ordinaryAp (context G X) (Sigma.subTy X (base G X)) (Sigma.subTy Y (base G X))
    (Sigma.subTm (Sigma.InjectiveFiber.genericFirst G X) (Sigma.weaken (Sigma.pairwiseContext G X) (Sigma.pairwiseBody G X)))
    (Sigma.subTm (Sigma.InjectiveFiber.genericSecond G X) (Sigma.weaken (Sigma.pairwiseContext G X) (Sigma.pairwiseBody G X)))
    (Sigma.generic (Sigma.pairwiseContext G X) (Sigma.pairwiseBody G X))
    (Sigma.subTm f (Sigma.lift (context G X) X (base G X)))

def actionTyped (hX : Sigma.Ty (Ω := Ξ) G X) (hY : Sigma.Ty (Ω := Ξ) G Y)
    (hf : Sigma.Tm (Ω := Ξ) (Sigma.extend G X) (Sigma.subTy Y (Sigma.weaken G X)) f) :
    Sigma.Tm (Ω := Ξ) (context G X)
      (Sigma.subTy (Sigma.InjectiveFiber.imageRelation G X Y f)
        (Sigma.weaken (Sigma.pairwiseContext G X) (Sigma.pairwiseBody G X))) (action G X Y f) := by
  have ht := Sigma.InjectiveFiber.genericBaseSub hX
  have hx0 := Sigma.InjectiveFiber.genericFirstTerm hX
  have hy0 := Sigma.InjectiveFiber.genericSecondTerm hX
  have hdup := Sigma.pairwiseDuplicateDerivation hX
  have hQ := (hX.generic.substitute hdup.weaken).identity hdup.generic
  have hw := hQ.weaken
  have hs := ht.comp hw
  have hx := (hx0.substitute hw).convert (hX.subComp ht hw)
  have hy := (hy0.substitute hw).convert (hX.subComp ht hw)
  have bodyEq : Sigma.Equal (Ω := Ξ) (Sigma.pairwiseBody G X)
      (Sigma.identity (Sigma.subTy X (Sigma.InjectiveFiber.genericBase G X))
        (Sigma.InjectiveFiber.genericFirst G X) (Sigma.InjectiveFiber.genericSecond G X)) :=
    Sigma.Equal.identity (hX.subComp hX.weaken hdup.weaken) (.reflexive _) (.reflexive _)
  have bodyUnder := (Sigma.Equal.subTy bodyEq (.reflexive _)).transitive
    ((hx0.identitySub hy0 hw).transitive
      (Sigma.Equal.identity (hX.subComp ht hw) (.reflexive _) (.reflexive _)))
  have hp := hQ.generic.convert bodyUnder
  have hact := Sigma.Tm.ordinaryAp (hY.substitute hs)
    (Sigma.FiberNormalization.pulledMapType hX hY hf hs) hx hy hp
  have actionConverted := hact.convert (Sigma.Equal.identity (.reflexive _)
    (applyPulled hX hf hs hx) (applyPulled hX hf hs hy))
  have hex := Sigma.InjectiveFiber.applyAtTerm hX hY hf ht hx0
  have hey := Sigma.InjectiveFiber.applyAtTerm hX hY hf ht hy0
  have targetEq := (hex.identitySub hey hw).transitive
    (Sigma.Equal.identity (hY.subComp ht hw)
      (Sigma.InjectiveFiber.applyAtSub hX hY hf ht hx0 hw)
      (Sigma.InjectiveFiber.applyAtSub hX hY hf ht hy0 hw))
  exact actionConverted.convert targetEq.symmetric

end SquareKit.Internal.DependentJudgments.Sigma.PathMap
