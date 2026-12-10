import SquareKit.Internal.DependentJudgments.Sigma.PairPaths
import SquareKit.Internal.DependentJudgments.Sigma.ReindexAuthoring

/-! Paths in fibers from a uniform open injectivity witness. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.InjectiveFiber
open GuardedTheory SquareKit.Internal.DependentJudgments.Sigma
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Sigma.Judgment V)}
variable {Γ Δ Θ A C e i σ τ x y z p q d : Sigma.Expression V}

abbrev reverseFamily (Γ A x : Sigma.Expression V) :=
  Sigma.identity (Sigma.subTy A (Sigma.weaken Γ A)) (Sigma.generic Γ A) (Sigma.subTm x (Sigma.weaken Γ A))
abbrev reverse (Γ A x y p : Sigma.Expression V) :=
  Sigma.transport Γ A (reverseFamily Γ A x) x y p (Sigma.reflexivity A x)

def reverseAt (hx : Sigma.Tm (Ω := Ω) Γ A x) (hy : Sigma.Tm (Ω := Ω) Γ A y) :
    Sigma.Equal (Ω := Ω) (Sigma.subTy (reverseFamily Γ A x) (Sigma.sectionSub Γ A y)) (Sigma.identity A y x) :=
  (hx.family.generic.identitySub (hx.substitute hx.family.weaken) hy.section).transitive
    (Sigma.Equal.identity (hx.family.weakenSection hy) hy.sectionGeneric (hx.weakenSection hy))

def reverseTerm (hx : Sigma.Tm (Ω := Ω) Γ A x) (hy : Sigma.Tm (Ω := Ω) Γ A y)
    (hp : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) p) :
    Sigma.Tm (Ω := Ω) Γ (Sigma.identity A y x) (reverse Γ A x y p) :=
  (Sigma.Tm.transport (hx.family.generic.identity (hx.substitute hx.family.weaken)) hx hy hp
    (hx.reflexivity.convert (reverseAt hx hx).symmetric)).convert (reverseAt hx hy)

abbrev sameImage (Γ A x y z p q : Sigma.Expression V) := Sigma.concat Γ A x z y p (reverse Γ A y z q)
def sameImageTerm (hx : Sigma.Tm (Ω := Ω) Γ A x) (hy : Sigma.Tm (Ω := Ω) Γ A y) (hz : Sigma.Tm (Ω := Ω) Γ A z)
    (hp : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x z) p) (hq : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A y z) q) :
    Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) (sameImage Γ A x y z p q) :=
  Sigma.Tm.concat hx hz hy hp (reverseTerm hy hz hq)

abbrev applyAt (A e σ x : Sigma.Expression V) := Sigma.subTm e (Sigma.pairSub A σ x)
def applyAtTerm (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e)
    (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) (hx : Sigma.Tm (Ω := Ω) Δ (Sigma.subTy A σ) x) :
    Sigma.Tm (Ω := Ω) Δ (Sigma.subTy C σ) (applyAt A e σ x) :=
  (he.substitute (Sigma.Sub.pair hA hs hx)).convert
    ((hC.subComp hA.weaken (Sigma.Sub.pair hA hs hx)).transitive
      (Sigma.Equal.subTy (.reflexive _) (hA.weakenPair hs hx)))

def applyAtSub (hA : Sigma.Ty (Ω := Ω) Γ A) (_hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e)
    (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) (hx : Sigma.Tm (Ω := Ω) Δ (Sigma.subTy A σ) x)
    (ht : Sigma.Sub (Ω := Ω) Θ Δ τ) :
    Sigma.Equal (Ω := Ω) (Sigma.subTm (applyAt A e σ x) τ) (applyAt A e (Sigma.comp σ τ) (Sigma.subTm x τ)) :=
  (he.subComp (Sigma.Sub.pair hA hs hx) ht).transitive
    (Sigma.Equal.subTm (.reflexive _) (hA.pairComp hs hx ht))

abbrev genericBase (Γ A : Sigma.Expression V) := Sigma.comp (Sigma.weaken Γ A) (Sigma.weaken (Sigma.extend Γ A) (Sigma.pairwiseDuplicate Γ A))
abbrev genericFirst (Γ A : Sigma.Expression V) := Sigma.subTm (Sigma.generic Γ A) (Sigma.weaken (Sigma.extend Γ A) (Sigma.pairwiseDuplicate Γ A))
abbrev genericSecond (Γ A : Sigma.Expression V) := Sigma.generic (Sigma.extend Γ A) (Sigma.pairwiseDuplicate Γ A)

def genericBaseSub (hA : Sigma.Ty (Ω := Ω) Γ A) : Sigma.Sub (Ω := Ω) (Sigma.pairwiseContext Γ A) Γ (genericBase Γ A) :=
  hA.weaken.comp (Sigma.pairwiseDuplicateDerivation hA).weaken

def genericFirstTerm (hA : Sigma.Ty (Ω := Ω) Γ A) :
    Sigma.Tm (Ω := Ω) (Sigma.pairwiseContext Γ A) (Sigma.subTy A (genericBase Γ A)) (genericFirst Γ A) :=
  (hA.generic.substitute (Sigma.pairwiseDuplicateDerivation hA).weaken).convert
    (hA.subComp hA.weaken (Sigma.pairwiseDuplicateDerivation hA).weaken)
def genericSecondTerm (hA : Sigma.Ty (Ω := Ω) Γ A) :
    Sigma.Tm (Ω := Ω) (Sigma.pairwiseContext Γ A) (Sigma.subTy A (genericBase Γ A)) (genericSecond Γ A) :=
  (Sigma.pairwiseDuplicateDerivation hA).generic.convert
    (hA.subComp hA.weaken (Sigma.pairwiseDuplicateDerivation hA).weaken)

abbrev imageRelation (Γ A C e : Sigma.Expression V) :=
  Sigma.identity (Sigma.subTy C (genericBase Γ A))
    (applyAt A e (genericBase Γ A) (genericFirst Γ A))
    (applyAt A e (genericBase Γ A) (genericSecond Γ A))
abbrev injectivityContext (Γ A C e : Sigma.Expression V) := Sigma.extend (Sigma.pairwiseContext Γ A) (imageRelation Γ A C e)
abbrev injectivityBody (Γ A C e : Sigma.Expression V) :=
  Sigma.subTy (Sigma.pairwiseBody Γ A) (Sigma.weaken (Sigma.pairwiseContext Γ A) (imageRelation Γ A C e))

def imageRelationType (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e) :
    Sigma.Ty (Ω := Ω) (Sigma.pairwiseContext Γ A) (imageRelation Γ A C e) :=
  (applyAtTerm hA hC he (genericBaseSub hA) (genericFirstTerm hA)).identity
    (applyAtTerm hA hC he (genericBaseSub hA) (genericSecondTerm hA))

section Instantiate
variable (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e)
    (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) (hx : Sigma.Tm (Ω := Ω) Δ (Sigma.subTy A σ) x) (hy : Sigma.Tm (Ω := Ω) Δ (Sigma.subTy A σ) y)

def genericBaseAt : Sigma.Equal (Ω := Ω) (Sigma.comp (genericBase Γ A) (Sigma.pairwiseMap Γ A σ x y)) σ :=
  (Sigma.Sub.assoc hA.weaken (Sigma.pairwiseDuplicateDerivation hA).weaken (Sigma.pairwiseMapDerivation hA hs hx hy)).transitive
    ((Sigma.Equal.comp (.reflexive _) (Sigma.pairwiseMapFirst hA hs hx hy)).transitive (hA.weakenPair hs hx))

def imageFirstAt : Sigma.Equal (Ω := Ω)
    (Sigma.subTm (applyAt A e (genericBase Γ A) (genericFirst Γ A)) (Sigma.pairwiseMap Γ A σ x y)) (applyAt A e σ x) :=
  (applyAtSub hA hC he (genericBaseSub hA) (genericFirstTerm hA) (Sigma.pairwiseMapDerivation hA hs hx hy)).transitive
    (Sigma.Equal.subTm (.reflexive _)
      (Sigma.Equal.pairSub (.reflexive _) (genericBaseAt hA hs hx hy) (Sigma.pairwiseLeftValue hA hs hx hy)))

def imageSecondAt : Sigma.Equal (Ω := Ω)
    (Sigma.subTm (applyAt A e (genericBase Γ A) (genericSecond Γ A)) (Sigma.pairwiseMap Γ A σ x y)) (applyAt A e σ y) :=
  (applyAtSub hA hC he (genericBaseSub hA) (genericSecondTerm hA) (Sigma.pairwiseMapDerivation hA hs hx hy)).transitive
    (Sigma.Equal.subTm (.reflexive _)
      (Sigma.Equal.pairSub (.reflexive _) (genericBaseAt hA hs hx hy) (Sigma.pairwiseRightValue hA hs hx hy)))

def imageRelationAt : Sigma.Equal (Ω := Ω) (Sigma.subTy (imageRelation Γ A C e) (Sigma.pairwiseMap Γ A σ x y))
    (Sigma.identity (Sigma.subTy C σ) (applyAt A e σ x) (applyAt A e σ y)) :=
  ((applyAtTerm hA hC he (genericBaseSub hA) (genericFirstTerm hA)).identitySub
    (applyAtTerm hA hC he (genericBaseSub hA) (genericSecondTerm hA)) (Sigma.pairwiseMapDerivation hA hs hx hy)).transitive
    (Sigma.Equal.identity
      ((hC.subComp (genericBaseSub hA) (Sigma.pairwiseMapDerivation hA hs hx hy)).transitive
        (Sigma.Equal.subTy (.reflexive _) (genericBaseAt hA hs hx hy)))
      (imageFirstAt hA hC he hs hx hy) (imageSecondAt hA hC he hs hx hy))

abbrev injectivityApply (Γ A C e σ x y p d : Sigma.Expression V) :=
  Sigma.subTm d (Sigma.pairSub (imageRelation Γ A C e) (Sigma.pairwiseMap Γ A σ x y) p)

def injectivityApplyTerm
    (hp : Sigma.Tm (Ω := Ω) Δ (Sigma.identity (Sigma.subTy C σ) (applyAt A e σ x) (applyAt A e σ y)) p)
    (hinj : Sigma.Tm (Ω := Ω) (injectivityContext Γ A C e) (injectivityBody Γ A C e) d) :
    Sigma.Tm (Ω := Ω) Δ (Sigma.identity (Sigma.subTy A σ) x y) (injectivityApply Γ A C e σ x y p d) := by
  have hR := imageRelationType hA hC he
  have hbody : Sigma.Ty (Ω := Ω) (Sigma.pairwiseContext Γ A) (Sigma.pairwiseBody Γ A) :=
    (hA.generic.substitute (Sigma.pairwiseDuplicateDerivation hA).weaken).identity (Sigma.pairwiseDuplicateDerivation hA).generic
  have hp' := hp.convert (imageRelationAt hA hC he hs hx hy).symmetric
  have hu := Sigma.pairwiseMapDerivation hA hs hx hy
  have hsub := Sigma.Sub.pair hR hu hp'
  exact (hinj.substitute hsub).convert
    ((hbody.subComp hR.weaken hsub).transitive
      ((Sigma.Equal.subTy (.reflexive _) (hR.weakenPair hu hp')).transitive (Sigma.pairwiseBodySub hA hs hx hy)))
end Instantiate

abbrev fiberBody (Γ A C e i : Sigma.Expression V) := Sigma.identity (Sigma.subTy C (Sigma.weaken Γ A)) e (Sigma.subTm i (Sigma.weaken Γ A))
def fiberBodyType (hA : Sigma.Ty (Ω := Ω) Γ A) (_hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e) (hi : Sigma.Tm (Ω := Ω) Γ C i) :
    Sigma.Ty (Ω := Ω) (Sigma.extend Γ A) (fiberBody Γ A C e i) := he.identity (hi.substitute hA.weaken)

def fiberBodyAt (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e) (hi : Sigma.Tm (Ω := Ω) Γ C i)
    (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) (hx : Sigma.Tm (Ω := Ω) Δ (Sigma.subTy A σ) x) :
    Sigma.Equal (Ω := Ω) (Sigma.subTy (fiberBody Γ A C e i) (Sigma.pairSub A σ x))
      (Sigma.identity (Sigma.subTy C σ) (applyAt A e σ x) (Sigma.subTm i σ)) :=
  (he.identitySub (hi.substitute hA.weaken) (Sigma.Sub.pair hA hs hx)).transitive
    (Sigma.Equal.identity
      ((hC.subComp hA.weaken (Sigma.Sub.pair hA hs hx)).transitive (Sigma.Equal.subTy (.reflexive _) (hA.weakenPair hs hx)))
      (.reflexive _)
      ((hi.subComp hA.weaken (Sigma.Sub.pair hA hs hx)).transitive (Sigma.Equal.subTm (.reflexive _) (hA.weakenPair hs hx))))


abbrev lift (Δ A σ : Sigma.Expression V) := Sigma.lift Δ A σ

def liftSub (hA : Sigma.Ty (Ω := Ω) Γ A) (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) :
    Sigma.Sub (Ω := Ω) (Sigma.extend Δ (Sigma.subTy A σ)) (Sigma.extend Γ A) (lift Δ A σ) :=
  Sigma.Sub.pair hA (hs.comp (hA.substitute hs).weaken)
    ((hA.substitute hs).generic.convert (hA.subComp hs (hA.substitute hs).weaken))

def liftSection (hA : Sigma.Ty (Ω := Ω) Γ A) (hs : Sigma.Sub (Ω := Ω) Δ Γ σ)
    (hx : Sigma.Tm (Ω := Ω) Δ (Sigma.subTy A σ) x) :
    Sigma.Equal (Ω := Ω)
      (Sigma.comp (lift Δ A σ) (Sigma.sectionSub Δ (Sigma.subTy A σ) x))
      (Sigma.pairSub A σ x) :=
  (hA.pairComp (hs.comp (hA.substitute hs).weaken)
    ((hA.substitute hs).generic.convert (hA.subComp hs (hA.substitute hs).weaken)) hx.section).transitive
    (Sigma.Equal.pairSub (.reflexive _)
      ((Sigma.Sub.assoc hs (hA.substitute hs).weaken hx.section).transitive
        ((Sigma.Equal.comp (.reflexive _) hx.sectionWeaken).transitive hs.idRight)) hx.sectionGeneric)

def fiberPulledAt (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e)
    (hi : Sigma.Tm (Ω := Ω) Γ C i) (hs : Sigma.Sub (Ω := Ω) Δ Γ σ)
    (hx : Sigma.Tm (Ω := Ω) Δ (Sigma.subTy A σ) x) :
    Sigma.Equal (Ω := Ω)
      (Sigma.subTy (Sigma.subTy (fiberBody Γ A C e i) (lift Δ A σ))
        (Sigma.sectionSub Δ (Sigma.subTy A σ) x))
      (Sigma.identity (Sigma.subTy C σ) (applyAt A e σ x) (Sigma.subTm i σ)) :=
  ((fiberBodyType hA hC he hi).subComp (liftSub hA hs) hx.section).transitive
    ((Sigma.Equal.subTy (.reflexive _) (liftSection hA hs hx)).transitive
      (fiberBodyAt hA hC he hi hs hx))

abbrev reindexedFiber (Γ Δ A C e i σ : Sigma.Expression V) :=
  Sigma.sigma (Sigma.subTy A σ) (Sigma.subTy (fiberBody Γ A C e i) (lift Δ A σ))

/-- A typed source witness; the construction uses the supplied open injectivity proof. -/
def fiberPathUnder {w : Sigma.Expression V}
    (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e)
    (hi : Sigma.Tm (Ω := Ω) Γ C i) (hs : Sigma.Sub (Ω := Ω) Δ Γ σ)
    (hz : Sigma.Tm (Ω := Ω) Δ (reindexedFiber Γ Δ A C e i σ) z)
    (hw : Sigma.Tm (Ω := Ω) Δ (reindexedFiber Γ Δ A C e i σ) w)
    (hinj : Sigma.Tm (Ω := Ω) (injectivityContext Γ A C e) (injectivityBody Γ A C e) d)
    (hprop : Sigma.Tm (Ω := Ω)
      (Sigma.pairwiseContext (Sigma.extend Δ (Sigma.subTy A σ))
        (Sigma.subTy (fiberBody Γ A C e i) (lift Δ A σ)))
      (Sigma.pairwiseBody (Sigma.extend Δ (Sigma.subTy A σ))
        (Sigma.subTy (fiberBody Γ A C e i) (lift Δ A σ))) q) :
    Σ t, Sigma.Tm (Ω := Ω) Δ (Sigma.identity (reindexedFiber Γ Δ A C e i σ) z w) t := by
  have hB := fiberBodyType hA hC he hi
  have hAr := hA.substitute hs
  have hBr := hB.substitute (liftSub hA hs)
  have hx := Sigma.Tm.sigmaFirst hAr hBr hz
  have hy := Sigma.Tm.sigmaFirst hAr hBr hw
  have hqz := (Sigma.Tm.sigmaSecond hAr hBr hz).convert (fiberPulledAt hA hC he hi hs hx)
  have hqw := (Sigma.Tm.sigmaSecond hAr hBr hw).convert (fiberPulledAt hA hC he hi hs hy)
  have imagePath := sameImageTerm (applyAtTerm hA hC he hs hx) (applyAtTerm hA hC he hs hy)
    (hi.substitute hs) hqz hqw
  have firstPath := injectivityApplyTerm hA hC he hs hx hy imagePath hinj
  exact ⟨_, Sigma.Tm.propFiberPath hAr hBr hz hw firstPath hprop⟩


abbrev fiber (Γ A C e i : Sigma.Expression V) := Sigma.sigma A (fiberBody Γ A C e i)
abbrev fiberPairContext (Γ A C e i : Sigma.Expression V) := Sigma.pairwiseContext Γ (fiber Γ A C e i)
abbrev fiberPairBase (Γ A C e i : Sigma.Expression V) := genericBase Γ (fiber Γ A C e i)
abbrev pulledFiberBody (Γ A C e i : Sigma.Expression V) :=
  Sigma.subTy (fiberBody Γ A C e i) (lift (fiberPairContext Γ A C e i) A (fiberPairBase Γ A C e i))
abbrev pulledFiberFirst (Γ A C e i : Sigma.Expression V) := Sigma.subTy A (fiberPairBase Γ A C e i)

def fiberPairwiseOfReindexing
    (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e)
    (hi : Sigma.Tm (Ω := Ω) Γ C i)
    (hinj : Sigma.Tm (Ω := Ω) (injectivityContext Γ A C e) (injectivityBody Γ A C e) d)
    (hSigma : Sigma.Equal (Ω := Ω)
      (Sigma.subTy (fiber Γ A C e i) (fiberPairBase Γ A C e i))
      (Sigma.sigma (pulledFiberFirst Γ A C e i) (pulledFiberBody Γ A C e i)))
    (hprop : Sigma.Tm (Ω := Ω)
      (Sigma.pairwiseContext
        (Sigma.extend (fiberPairContext Γ A C e i) (pulledFiberFirst Γ A C e i))
        (pulledFiberBody Γ A C e i))
      (Sigma.pairwiseBody
        (Sigma.extend (fiberPairContext Γ A C e i) (pulledFiberFirst Γ A C e i))
        (pulledFiberBody Γ A C e i)) q) :
    Σ t, Sigma.Tm (Ω := Ω) (fiberPairContext Γ A C e i)
      (Sigma.pairwiseBody Γ (fiber Γ A C e i)) t := by
  have hB := fiberBodyType hA hC he hi
  have hF := hA.sigma hB
  have hs := genericBaseSub hF
  have hz := (genericFirstTerm hF).convert hSigma
  have hw := (genericSecondTerm hF).convert hSigma
  let result := fiberPathUnder hA hC he hi hs hz hw hinj hprop
  refine ⟨result.1, result.2.convert ?_⟩
  exact Sigma.Equal.identity
    (hSigma.symmetric.transitive (hF.subComp hF.weaken (Sigma.pairwiseDuplicateDerivation hF).weaken).symmetric)
    (.reflexive _) (.reflexive _)

end SquareKit.Internal.DependentJudgments.Sigma.InjectiveFiber
