import SquareKit.Internal.DependentJudgments.Sigma.InjectiveFiber

/-! Contextual transport of map and injectivity data for fiber normalization. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberNormalization
open GuardedTheory
open Sigma.InjectiveFiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Sigma.Judgment V)}
variable {Γ Δ Θ A C e σ τ x y p d : Sigma.Expression V}

def liftPair (hA : Sigma.Ty (Ω := Ω) Γ A) (hs : Sigma.Sub (Ω := Ω) Δ Γ σ)
    (ht : Sigma.Sub (Ω := Ω) Θ Δ τ)
    (hx : Sigma.Tm (Ω := Ω) Θ (subTy (subTy A σ) τ) x) :
    Sigma.Equal (Ω := Ω)
      (comp (Sigma.lift Δ A σ) (pairSub (subTy A σ) τ x))
      (pairSub A (comp σ τ) x) := by
  have hAr := hA.substitute hs
  have hp := Sigma.Sub.pair hAr ht hx
  have first := hA.pairComp (hs.comp hAr.weaken)
    (hAr.generic.convert (hA.subComp hs hAr.weaken)) hp
  have base := (hs.assoc hAr.weaken hp).transitive
    (Sigma.Equal.comp (.reflexive _) (hAr.weakenPair ht hx))
  exact first.transitive (Sigma.Equal.pairSub (.reflexive _) base (hAr.variablePair ht hx))

def pulledMapType (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e)
    (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) :
    Sigma.Tm (Ω := Ω) (extend Δ (subTy A σ))
      (subTy (subTy C σ) (weaken Δ (subTy A σ)))
      (subTm e (Sigma.lift Δ A σ)) := by
  have hAr := hA.substitute hs
  have hl := liftSub hA hs
  have hov := hA.weakenPair (hs.comp hAr.weaken)
    (hAr.generic.convert (hA.subComp hs hAr.weaken))
  exact (he.substitute hl).convert
    ((hC.subComp hA.weaken hl).transitive
      ((Sigma.Equal.subTy (.reflexive _) hov).transitive (hC.subComp hs hAr.weaken).symmetric))

def pulledApply (hA : Sigma.Ty (Ω := Ω) Γ A)
    (he : Sigma.Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e)
    (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) (ht : Sigma.Sub (Ω := Ω) Θ Δ τ)
    (hx : Sigma.Tm (Ω := Ω) Θ (subTy (subTy A σ) τ) x) :
    Sigma.Equal (Ω := Ω)
      (applyAt (subTy A σ) (subTm e (Sigma.lift Δ A σ)) τ x)
      (applyAt A e (comp σ τ) x) :=
  (he.subComp (liftSub hA hs) (Sigma.Sub.pair (hA.substitute hs) ht hx)).transitive
    (Sigma.Equal.subTm (.reflexive _) (liftPair hA hs ht hx))

def pulledInjectivityAt (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e)
    (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) (ht : Sigma.Sub (Ω := Ω) Θ Δ τ)
    (hx : Sigma.Tm (Ω := Ω) Θ (subTy (subTy A σ) τ) x)
    (hy : Sigma.Tm (Ω := Ω) Θ (subTy (subTy A σ) τ) y)
    (hp : Sigma.Tm (Ω := Ω) Θ
      (identity (subTy (subTy C σ) τ)
        (applyAt (subTy A σ) (subTm e (Sigma.lift Δ A σ)) τ x)
        (applyAt (subTy A σ) (subTm e (Sigma.lift Δ A σ)) τ y)) p)
    (hinj : Sigma.Tm (Ω := Ω) (injectivityContext Γ A C e) (injectivityBody Γ A C e) d) :
    Sigma.Tm (Ω := Ω) Θ (identity (subTy (subTy A σ) τ) x y)
      (injectivityApply Γ A C e (comp σ τ) x y p d) := by
  have hx' := hx.convert (hA.subComp hs ht)
  have hy' := hy.convert (hA.subComp hs ht)
  have hp' := hp.convert (Sigma.Equal.identity (hC.subComp hs ht)
    (pulledApply hA he hs ht hx) (pulledApply hA he hs ht hy))
  exact (injectivityApplyTerm hA hC he (hs.comp ht) hx' hy' hp' hinj).convert
    (Sigma.Equal.identity (hA.subComp hs ht).symmetric (.reflexive _) (.reflexive _))


def pulledInjectivity (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e)
    (hinj : Sigma.Tm (Ω := Ω) (injectivityContext Γ A C e) (injectivityBody Γ A C e) d)
    (hs : Sigma.Sub (Ω := Ω) Δ Γ σ) :
    Σ t, Sigma.Tm (Ω := Ω)
      (injectivityContext Δ (subTy A σ) (subTy C σ) (subTm e (Sigma.lift Δ A σ)))
      (injectivityBody Δ (subTy A σ) (subTy C σ) (subTm e (Sigma.lift Δ A σ))) t := by
  have hAr := hA.substitute hs
  have hCr := hC.substitute hs
  have her := pulledMapType hA hC he hs
  have ht := genericBaseSub hAr
  have hx0 := genericFirstTerm hAr
  have hy0 := genericSecondTerm hAr
  have hR := imageRelationType hAr hCr her
  have hw := hR.weaken
  have hx := (hx0.substitute hw).convert (hAr.subComp ht hw)
  have hy := (hy0.substitute hw).convert (hAr.subComp ht hw)
  have hex := applyAtTerm hAr hCr her ht hx0
  have hey := applyAtTerm hAr hCr her ht hy0
  have hp := hR.generic.convert
    ((hex.identitySub hey hw).transitive
      (Sigma.Equal.identity (hCr.subComp ht hw)
        (applyAtSub hAr hCr her ht hx0 hw) (applyAtSub hAr hCr her ht hy0 hw)))
  have result := pulledInjectivityAt hA hC he hs (ht.comp hw) hx hy hp hinj
  have bodyEq : Sigma.Equal (Ω := Ω)
      (pairwiseBody Δ (subTy A σ))
      (identity (subTy (subTy A σ) (genericBase Δ (subTy A σ)))
        (genericFirst Δ (subTy A σ)) (genericSecond Δ (subTy A σ))) :=
    Sigma.Equal.identity (hAr.subComp hAr.weaken (pairwiseDuplicateDerivation hAr).weaken)
      (.reflexive _) (.reflexive _)
  have bodyUnder := (Sigma.Equal.subTy bodyEq (.reflexive _)).transitive
    ((hx0.identitySub hy0 hw).transitive
      (Sigma.Equal.identity (hAr.subComp ht hw) (.reflexive _) (.reflexive _)))
  exact ⟨_, result.convert bodyUnder.symmetric⟩


abbrev graphBase (Γ A C e : Sigma.Expression V) := pairSub C (weaken Γ A) e
abbrev graphPoint (Γ A C e : Sigma.Expression V) :=
  pairSub (subTy A (weaken Γ C)) (graphBase Γ A C e) (generic Γ A)
abbrev graphBody (Γ A C e : Sigma.Expression V) :=
  fiberBody (extend Γ C) (subTy A (weaken Γ C)) (subTy C (weaken Γ C))
    (subTm e (Sigma.lift (extend Γ C) A (weaken Γ C))) (generic Γ C)
abbrev graphSection (Γ A C e : Sigma.Expression V) :=
  pairSub (graphBody Γ A C e) (graphPoint Γ A C e) (reflexivity (subTy C (weaken Γ A)) e)

section Graph
variable (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) e)

private def graphBaseSub : Sigma.Sub (Ω := Ω) (extend Γ A) (extend Γ C) (graphBase Γ A C e) :=
  Sigma.Sub.pair hC hA.weaken he

private def graphPointTerm : Sigma.Tm (Ω := Ω) (extend Γ A)
    (subTy (subTy A (weaken Γ C)) (graphBase Γ A C e)) (generic Γ A) :=
  hA.generic.convert ((hA.subComp hC.weaken (graphBaseSub hA hC he)).transitive
    (Sigma.Equal.subTy (.reflexive _) (hC.weakenPair hA.weaken he))).symmetric

private def graphPointSub : Sigma.Sub (Ω := Ω) (extend Γ A)
    (extend (extend Γ C) (subTy A (weaken Γ C))) (graphPoint Γ A C e) :=
  Sigma.Sub.pair (hA.substitute hC.weaken) (graphBaseSub hA hC he) (graphPointTerm hA hC he)

private def graphPointLift : Sigma.Equal (Ω := Ω)
    (comp (Sigma.lift (extend Γ C) A (weaken Γ C)) (graphPoint Γ A C e))
    (identitySub (extend Γ A)) := by
  have h := liftPair hA hC.weaken (graphBaseSub hA hC he) (graphPointTerm hA hC he)
  have hid := (Sigma.Equal.pairSub (.reflexive _) hA.weaken.idRight hA.generic.subId).symmetric.transitive
    (hA.pairEta hA.extend.identity)
  exact h.transitive ((Sigma.Equal.pairSub (.reflexive _) (hC.weakenPair hA.weaken he) (.reflexive _)).transitive hid)

private def graphBodyType : Sigma.Ty (Ω := Ω)
    (extend (extend Γ C) (subTy A (weaken Γ C))) (graphBody Γ A C e) :=
  (pulledMapType hA hC he hC.weaken).identity
    (hC.generic.substitute (hA.substitute hC.weaken).weaken)

private def graphWitnessTerm : Sigma.Tm (Ω := Ω) (extend Γ A)
    (subTy (graphBody Γ A C e) (graphPoint Γ A C e)) (reflexivity (subTy C (weaken Γ A)) e) := by
  have hs := graphBaseSub hA hC he
  have hx := graphPointTerm hA hC he
  have hq := graphPointSub hA hC he
  have hAr := hA.substitute hC.weaken
  have hCr := hC.substitute hC.weaken
  have her := pulledMapType hA hC he hC.weaken
  have hi := hC.generic.substitute hAr.weaken
  have htype := (hCr.subComp hAr.weaken hq).transitive
    ((Sigma.Equal.subTy (.reflexive _) (hAr.weakenPair hs hx)).transitive
      ((hC.subComp hC.weaken hs).transitive (Sigma.Equal.subTy (.reflexive _) (hC.weakenPair hA.weaken he))))
  have hleft := (he.subComp (liftSub hA hC.weaken) hq).transitive
    ((Sigma.Equal.subTm (.reflexive _) (graphPointLift hA hC he)).transitive he.subId)
  have hright := (hC.generic.subComp hAr.weaken hq).transitive
    ((Sigma.Equal.subTm (.reflexive _) (hAr.weakenPair hs hx)).transitive (hC.variablePair hA.weaken he))
  have hbody := (her.identitySub hi hq).transitive (Sigma.Equal.identity htype hleft hright)
  exact he.reflexivity.convert hbody.symmetric

/-- Every original element supplies its own graph witness, without an embedding assumption. -/
def graphSectionSub : Sigma.Sub (Ω := Ω) (extend Γ A)
    (extend (extend (extend Γ C) (subTy A (weaken Γ C))) (graphBody Γ A C e))
    (graphSection Γ A C e) :=
  Sigma.Sub.pair (graphBodyType hA hC he) (graphPointSub hA hC he) (graphWitnessTerm hA hC he)

/-- The graph witness retains the original base point. -/
def graphSectionOver : Sigma.Equal (Ω := Ω)
    (comp (comp (weaken Γ C)
      (comp (weaken (extend Γ C) (subTy A (weaken Γ C)))
        (weaken (extend (extend Γ C) (subTy A (weaken Γ C))) (graphBody Γ A C e))))
      (graphSection Γ A C e)) (weaken Γ A) := by
  have ha := hA.substitute hC.weaken
  have hb := graphBodyType hA hC he
  have hs := graphBaseSub hA hC he
  have hx := graphPointTerm hA hC he
  have hq := graphPointSub hA hC he
  have hp := graphWitnessTerm hA hC he
  have hz := graphSectionSub hA hC he
  have inner := (ha.weaken.assoc hb.weaken hz).transitive
    ((Sigma.Equal.comp (.reflexive _) (hb.weakenPair hq hp)).transitive (ha.weakenPair hs hx))
  exact (hC.weaken.assoc (ha.weaken.comp hb.weaken) hz).transitive
    ((Sigma.Equal.comp (.reflexive _) inner).transitive (hC.weakenPair hA.weaken he))

def graphSectionRetraction : Sigma.Equal (Ω := Ω)
    (comp (comp (Sigma.lift (extend Γ C) A (weaken Γ C))
      (weaken (extend (extend Γ C) (subTy A (weaken Γ C))) (graphBody Γ A C e)))
      (graphSection Γ A C e)) (identitySub (extend Γ A)) := by
  have hb := graphBodyType hA hC he
  have hq := graphPointSub hA hC he
  have hp := graphWitnessTerm hA hC he
  exact ((liftSub hA hC.weaken).assoc hb.weaken (graphSectionSub hA hC he)).transitive
    ((Sigma.Equal.comp (.reflexive _) (hb.weakenPair hq hp)).transitive (graphPointLift hA hC he))

def graphSectionIndex : Sigma.Equal (Ω := Ω)
    (comp (comp (weaken (extend Γ C) (subTy A (weaken Γ C)))
      (weaken (extend (extend Γ C) (subTy A (weaken Γ C))) (graphBody Γ A C e)))
      (graphSection Γ A C e)) (graphBase Γ A C e) := by
  have ha := hA.substitute hC.weaken
  have hb := graphBodyType hA hC he
  exact (ha.weaken.assoc hb.weaken (graphSectionSub hA hC he)).transitive
    ((Sigma.Equal.comp (.reflexive _) (hb.weakenPair (graphPointSub hA hC he) (graphWitnessTerm hA hC he))).transitive
      (ha.weakenPair (graphBaseSub hA hC he) (graphPointTerm hA hC he)))

end Graph

/-- Coordinate beta and a base equation establish a context-substitution retraction. -/
def coordinateRetraction {B t : Sigma.Expression V} (hA : Sigma.Ty (Ω := Ω) Γ A)
    (hB : Sigma.Ty (Ω := Ω) Γ B)
    (hs : Sigma.Sub (Ω := Ω) (extend Γ A) (extend Γ B) σ)
    (ht : Sigma.Tm (Ω := Ω) (extend Γ B) (subTy A (weaken Γ B)) t)
    (hp : Sigma.Equal (Ω := Ω) (comp (weaken Γ B) σ) (weaken Γ A))
    (hbeta : Sigma.Equal (Ω := Ω) (subTm t σ) (generic Γ A)) :
    Sigma.Equal (Ω := Ω) (comp (pairSub A (weaken Γ B) t) σ) (identitySub (extend Γ A)) := by
  have eta := (Sigma.Equal.pairSub (.reflexive _) hA.weaken.idRight hA.generic.subId).symmetric.transitive
    (hA.pairEta hA.extend.identity)
  exact (hA.pairComp hB.weaken ht hs).transitive
    ((Sigma.Equal.pairSub (.reflexive _) hp hbeta).transitive eta)

end SquareKit.Internal.DependentJudgments.Sigma.FiberNormalization
