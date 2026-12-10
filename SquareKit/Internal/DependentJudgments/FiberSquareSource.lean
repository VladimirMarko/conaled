import SquareKit.Internal.DependentJudgments.PathGroupoidSource

/-! The source homotopy square for a composite map with a fixed endpoint. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Contextual.FiberSquare
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ Θ X A B u v s a e b h σ τ y p : Expression V}

private abbrev applyUnder (A e σ y : Expression V) := subTm e (pair A σ y)
private def applyUnderTyped (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hs : Sub (Ω := Ω) Δ Γ σ) (hy : Tm (Ω := Ω) Δ (subTy A σ) y) :
    Tm (Ω := Ω) Δ (subTy B σ) (applyUnder A e σ y) :=
  (he.substitute (Sub.pair hA hs hy)).convert
    ((hB.subComp hA.weaken (Sub.pair hA hs hy)).transitive (Equal.subTy (.reflexive _) (hA.weakenPair hs hy)))

private def applyUnderSub (hA : Ty (Ω := Ω) Γ A)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hs : Sub (Ω := Ω) Δ Γ σ) (hy : Tm (Ω := Ω) Δ (subTy A σ) y)
    (ht : Sub (Ω := Ω) Θ Δ τ) :
    Equal (Ω := Ω) (subTm (applyUnder A e σ y) τ) (applyUnder A e (comp σ τ) (subTm y τ)) :=
  (he.subComp (Sub.pair hA hs hy) ht).transitive (Equal.subTm (.reflexive _) (hA.pairComp hs hy ht))

private abbrev pathMap (Γ A u σ y p : Expression V) := pair (pathFamily Γ A u) (pair A σ y) p

private def pathMapTyped (hu : Tm (Ω := Ω) Γ A u) (hs : Sub (Ω := Ω) Δ Γ σ)
    (hy : Tm (Ω := Ω) Δ (subTy A σ) y)
    (hp : Tm (Ω := Ω) Δ (identity (subTy A σ) (subTm u σ) y) p) :
    Sub (Ω := Ω) Δ (path A u) (pathMap Γ A u σ y p) := by
  have hpTy : Equal (Ω := Ω) (subTy (pathFamily Γ A u) (pair A σ y))
      (identity (subTy A σ) (subTm u σ) y) :=
    ((hu.substitute hu.family.weaken).identitySub hu.family.generic (Sub.pair hu.family hs hy)).transitive
      (Equal.identity
        ((hu.family.subComp hu.family.weaken (Sub.pair hu.family hs hy)).transitive (Equal.subTy (.reflexive _) (hu.family.weakenPair hs hy)))
        ((hu.subComp hu.family.weaken (Sub.pair hu.family hs hy)).transitive (Equal.subTm (.reflexive _) (hu.family.weakenPair hs hy)))
        (hu.family.variablePair hs hy))
  exact (Sub.pair hu.pathFamily (Sub.pair hu.family hs hy) (hp.convert hpTy.symmetric)).retarget hu.pathDef.symmetric

private def pathMapProjection (hu : Tm (Ω := Ω) Γ A u) (hs : Sub (Ω := Ω) Δ Γ σ)
    (hy : Tm (Ω := Ω) Δ (subTy A σ) y)
    (hp : Tm (Ω := Ω) Δ (identity (subTy A σ) (subTm u σ) y) p) :
    Equal (Ω := Ω) (comp (weaken (extend Γ A) (pathFamily Γ A u)) (pathMap Γ A u σ y p)) (pair A σ y) := by
  exact hu.pathFamily.weakenPair (Sub.pair hu.family hs hy) (by
    -- The pairing equation requires the unconverted supplied proof.
    exact hp.convert (by
      exact (((hu.substitute hu.family.weaken).identitySub hu.family.generic (Sub.pair hu.family hs hy)).transitive
        (Equal.identity
          ((hu.family.subComp hu.family.weaken (Sub.pair hu.family hs hy)).transitive (Equal.subTy (.reflexive _) (hu.family.weakenPair hs hy)))
          ((hu.subComp hu.family.weaken (Sub.pair hu.family hs hy)).transitive (Equal.subTm (.reflexive _) (hu.family.weakenPair hs hy)))
          (hu.family.variablePair hs hy))).symmetric))

private abbrev base (Γ X u : Expression V) := comp (weaken Γ X) (weaken (extend Γ X) (pathFamily Γ X u))
private abbrev movingA (Γ X u a : Expression V) := subTm a (weaken (extend Γ X) (pathFamily Γ X u))
private abbrev atU (Γ X u a : Expression V) := ordinaryApply Γ X u a
private abbrev actionA (Γ X A u a : Expression V) := basedJ X u (ordinaryApMotive Γ X A u a) (ordinaryApBranch Γ X A u a)
private abbrev mapA (Γ X A u a : Expression V) := pathMap Γ A (atU Γ X u a) (base Γ X u) (movingA Γ X u a) (actionA Γ X A u a)
private abbrev actionB (Γ X A B u a e : Expression V) := subTm
  (basedJ A (atU Γ X u a) (ordinaryApMotive Γ A B (atU Γ X u a) e) (ordinaryApBranch Γ A B (atU Γ X u a) e))
  (mapA Γ X A u a)

variable (hu : Tm (Ω := Ω) Γ X u) (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) Γ B)
  (ha : Tm (Ω := Ω) (extend Γ X) (subTy A (weaken Γ X)) a)
  (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)

private def baseTyped : Sub (Ω := Ω) (path X u) Γ (base Γ X u) := hu.family.weaken.comp hu.pathProjection

private def movingATyped : Tm (Ω := Ω) (path X u) (subTy A (base Γ X u)) (movingA Γ X u a) :=
  (ha.substitute hu.pathProjection).convert (hA.subComp hu.family.weaken hu.pathProjection)

private def actionATyped : Tm (Ω := Ω) (path X u)
    (identity (subTy A (base Γ X u)) (subTm (atU Γ X u a) (base Γ X u)) (movingA Γ X u a))
    (actionA Γ X A u a) := by
  have hj := hu.basedJ (Tm.ordinaryApMotive hA ha hu) (Tm.ordinaryApBranch hA ha hu)
  exact hj.convert (Equal.identity (hA.subComp hu.family.weaken hu.pathProjection)
    ((Tm.ordinaryApply hA ha hu).subComp hu.family.weaken hu.pathProjection) (.reflexive _))

private def mapATyped : Sub (Ω := Ω) (path X u) (path A (atU Γ X u a)) (mapA Γ X A u a) :=
  pathMapTyped (Tm.ordinaryApply hA ha hu) (baseTyped hu) (movingATyped hu hA ha) (actionATyped hu hA ha)

private def baseRoot : Equal (Ω := Ω) (comp (base Γ X u) (root X u)) (identitySub Γ) :=
  (hu.family.weaken.assoc hu.pathProjection hu.root).transitive
    ((Equal.comp (.reflexive _) hu.rootProjection).transitive hu.sectionWeaken)

private def movingARoot : Equal (Ω := Ω) (subTm (movingA Γ X u a) (root X u)) (atU Γ X u a) :=
  (ha.subComp hu.pathProjection hu.root).transitive (Equal.subTm (.reflexive _) hu.rootProjection)

private def actionARoot : Equal (Ω := Ω) (subTm (actionA Γ X A u a) (root X u))
    (reflexivity A (atU Γ X u a)) :=
  hu.basedJBeta (Tm.ordinaryApMotive hA ha hu) (Tm.ordinaryApBranch hA ha hu)

private def mapARoot : Equal (Ω := Ω) (comp (mapA Γ X A u a) (root X u)) (root A (atU Γ X u a)) := by
  have hAt := Tm.ordinaryApply hA ha hu
  have hρ := baseTyped hu
  have hy := movingATyped hu hA ha
  have hp := actionATyped hu hA ha
  have hpair := Sub.pair hA hρ hy
  have hpTy : Equal (Ω := Ω) (subTy (pathFamily Γ A (atU Γ X u a)) (pair A (base Γ X u) (movingA Γ X u a)))
      (identity (subTy A (base Γ X u)) (subTm (atU Γ X u a) (base Γ X u)) (movingA Γ X u a)) :=
    ((hAt.substitute hA.weaken).identitySub hA.generic hpair).transitive
      (Equal.identity
        ((hA.subComp hA.weaken hpair).transitive (Equal.subTy (.reflexive _) (hA.weakenPair hρ hy)))
        ((hAt.subComp hA.weaken hpair).transitive (Equal.subTm (.reflexive _) (hA.weakenPair hρ hy)))
        (hA.variablePair hρ hy))
  exact (hAt.pathFamily.pairComp hpair (hp.convert hpTy.symmetric) hu.root).transitive
    ((Equal.pair (.reflexive _)
      ((hA.pairComp hρ hy hu.root).transitive (Equal.pair (.reflexive _) (baseRoot hu) (movingARoot hu ha)))
      (actionARoot hu hA ha)).transitive hAt.rootDef.symmetric)

private def actionBRoot : Equal (Ω := Ω) (subTm (actionB Γ X A B u a e) (root X u))
    (reflexivity B (ordinaryApply Γ A (atU Γ X u a) e)) := by
  have hAt := Tm.ordinaryApply hA ha hu
  have hj := hAt.basedJ (Tm.ordinaryApMotive hB he hAt) (Tm.ordinaryApBranch hB he hAt)
  exact (hj.subComp (mapATyped hu hA ha) hu.root).transitive
    ((Equal.subTm (.reflexive _) (mapARoot hu hA ha)).transitive
      (hAt.basedJBeta (Tm.ordinaryApMotive hB he hAt) (Tm.ordinaryApBranch hB he hAt)))

private abbrev imageU (Γ X A u a e : Expression V) := ordinaryApply Γ A (atU Γ X u a) e
private abbrev imageV (Γ X A u a e : Expression V) := applyUnder A e (base Γ X u) (movingA Γ X u a)

private def actionBTyped : Tm (Ω := Ω) (path X u)
    (identity (subTy B (base Γ X u)) (subTm (imageU Γ X A u a e) (base Γ X u)) (imageV Γ X A u a e))
    (actionB Γ X A B u a e) := by
  have hau := Tm.ordinaryApply hA ha hu
  have heu := Tm.ordinaryApply hB he hau
  have hm := mapATyped hu hA ha
  have hproj := pathMapProjection hau (baseTyped hu) (movingATyped hu hA ha) (actionATyped hu hA ha)
  have hpair := Sub.pair hA (baseTyped hu) (movingATyped hu hA ha)
  have carrier : Equal (Ω := Ω)
      (subTy (transportMotive Γ A (subTy B (weaken Γ A)) (atU Γ X u a)) (mapA Γ X A u a))
      (subTy B (base Γ X u)) :=
    ((hB.substitute hA.weaken).subComp hau.pathProjection hm).transitive
      ((Equal.subTy (.reflexive _) hproj).transitive
        ((hB.subComp hA.weaken hpair).transitive
          (Equal.subTy (.reflexive _) (hA.weakenPair (baseTyped hu) (movingATyped hu hA ha)))))
  have left : Equal (Ω := Ω)
      (subTm (ordinaryApLeft Γ A (atU Γ X u a) e) (mapA Γ X A u a))
      (subTm (imageU Γ X A u a e) (base Γ X u)) :=
    ((heu.substitute hA.weaken).subComp hau.pathProjection hm).transitive
      ((Equal.subTm (.reflexive _) hproj).transitive
        ((heu.subComp hA.weaken hpair).transitive
          (Equal.subTm (.reflexive _) (hA.weakenPair (baseTyped hu) (movingATyped hu hA ha)))))
  have right := (he.subComp hau.pathProjection hm).transitive (Equal.subTm (.reflexive _) hproj)
  exact ((hau.basedJ (Tm.ordinaryApMotive hB he hau) (Tm.ordinaryApBranch hB he hau)).substitute hm).convert
    (((Tm.ordinaryApLeft hB he hau).identitySub (he.substitute hau.pathProjection) hm).transitive
      (Equal.identity carrier left right))

abbrev homotopyTy (Γ X A B a e b : Expression V) :=
  identity (subTy B (weaken Γ X)) (applyUnder A e (weaken Γ X) a) (subTm b (weaken Γ X))
private abbrev homotopyU (Γ X u h : Expression V) := subTm h (sectionSub Γ X u)
private abbrev homotopyV (Γ X u h : Expression V) := subTm h (weaken (extend Γ X) (pathFamily Γ X u))
variable (hb : Tm (Ω := Ω) Γ B b)
  (hh : Tm (Ω := Ω) (extend Γ X) (homotopyTy Γ X A B a e b) h)

private def homotopyUTyped : Tm (Ω := Ω) Γ (identity B (imageU Γ X A u a e) b) (homotopyU Γ X u h) := by
  have hi := applyUnderTyped hA hB he hu.family.weaken ha
  have hr := hb.substitute hu.family.weaken
  have hleft := (applyUnderSub hA he hu.family.weaken ha hu.section).transitive
    (Equal.subTm (.reflexive _) (Equal.pair (.reflexive _) hu.sectionWeaken (.reflexive _)))
  exact (hh.substitute hu.section).convert
    ((hi.identitySub hr hu.section).transitive
      (Equal.identity (hB.weakenSection hu) hleft (hb.weakenSection hu)))

private def homotopyVTyped : Tm (Ω := Ω) (path X u)
    (identity (subTy B (base Γ X u)) (imageV Γ X A u a e) (subTm b (base Γ X u))) (homotopyV Γ X u h) :=
  (hh.substitute hu.pathProjection).convert
    (((applyUnderTyped hA hB he hu.family.weaken ha).identitySub (hb.substitute hu.family.weaken) hu.pathProjection).transitive
      (Equal.identity (hB.subComp hu.family.weaken hu.pathProjection)
        (applyUnderSub hA he hu.family.weaken ha hu.pathProjection)
        (hb.subComp hu.family.weaken hu.pathProjection)))

private abbrev composite (Γ X A B u a e b h : Expression V) :=
  concat (path X u) (subTy B (base Γ X u)) (subTm (imageU Γ X A u a e) (base Γ X u))
    (imageV Γ X A u a e) (subTm b (base Γ X u)) (actionB Γ X A B u a e) (homotopyV Γ X u h)
private abbrev squareTy (Γ X A B u a e b h : Expression V) :=
  identity (identity (subTy B (base Γ X u)) (subTm (imageU Γ X A u a e) (base Γ X u)) (subTm b (base Γ X u)))
    (composite Γ X A B u a e b h) (subTm (homotopyU Γ X u h) (base Γ X u))

private def compositeTyped : Tm (Ω := Ω) (path X u)
    (identity (subTy B (base Γ X u)) (subTm (imageU Γ X A u a e) (base Γ X u)) (subTm b (base Γ X u)))
    (composite Γ X A B u a e b h) :=
  Tm.concat ((Tm.ordinaryApply hB he (Tm.ordinaryApply hA ha hu)).substitute (baseTyped hu))
    (applyUnderTyped hA hB he (baseTyped hu) (movingATyped hu hA ha)) (hb.substitute (baseTyped hu))
    (actionBTyped hu hA hB ha he) (homotopyVTyped hu hA hB ha he hb hh)

private def homotopyFixedTyped : Tm (Ω := Ω) (path X u)
    (identity (subTy B (base Γ X u)) (subTm (imageU Γ X A u a e) (base Γ X u)) (subTm b (base Γ X u)))
    (subTm (homotopyU Γ X u h) (base Γ X u)) :=
  ((homotopyUTyped hu hA hB ha he hb hh).substitute (baseTyped hu)).convert
    ((Tm.ordinaryApply hB he (Tm.ordinaryApply hA ha hu)).identitySub hb (baseTyped hu))

private def squareTyped : Ty (Ω := Ω) (path X u) (squareTy Γ X A B u a e b h) :=
  (compositeTyped hu hA hB ha he hb hh).identity (homotopyFixedTyped hu hA hB ha he hb hh)

private def baseTypeRoot (hC : Ty (Ω := Ω) Γ B) : Equal (Ω := Ω) (subTy (subTy B (base Γ X u)) (root X u)) B :=
  (hC.subComp (baseTyped hu) hu.root).transitive ((Equal.subTy (.reflexive _) (baseRoot hu)).transitive hC.subId)
private def baseTermRoot {C t : Expression V} (ht : Tm (Ω := Ω) Γ C t) :
    Equal (Ω := Ω) (subTm (subTm t (base Γ X u)) (root X u)) t :=
  (ht.subComp (baseTyped hu) hu.root).transitive ((Equal.subTm (.reflexive _) (baseRoot hu)).transitive ht.subId)

private def imageVRoot : Equal (Ω := Ω) (subTm (imageV Γ X A u a e) (root X u)) (imageU Γ X A u a e) :=
  (applyUnderSub hA he (baseTyped hu) (movingATyped hu hA ha) hu.root).transitive
    (Equal.subTm (.reflexive _) (Equal.pair (.reflexive _) (baseRoot hu) (movingARoot hu ha)))
private def homotopyVRoot : Equal (Ω := Ω) (subTm (homotopyV Γ X u h) (root X u)) (homotopyU Γ X u h) :=
  (hh.subComp hu.pathProjection hu.root).transitive (Equal.subTm (.reflexive _) hu.rootProjection)

private def squareRoot : Equal (Ω := Ω) (subTy (squareTy Γ X A B u a e b h) (root X u))
    (identity (identity B (imageU Γ X A u a e) b)
      (concat Γ B (imageU Γ X A u a e) (imageU Γ X A u a e) b
        (reflexivity B (imageU Γ X A u a e)) (homotopyU Γ X u h)) (homotopyU Γ X u h)) := by
  have heu := Tm.ordinaryApply hB he (Tm.ordinaryApply hA ha hu)
  have hev := applyUnderTyped hA hB he (baseTyped hu) (movingATyped hu hA ha)
  have hp := actionBTyped hu hA hB ha he
  have hq := homotopyVTyped hu hA hB ha he hb hh
  have hc := (Tm.concatSub (heu.substitute (baseTyped hu)) hev (hb.substitute (baseTyped hu)) hp hq hu.root).transitive
    (Equal.concat (.reflexive _) (baseTypeRoot hu hB) (baseTermRoot hu heu) (imageVRoot hu hA ha he)
      (baseTermRoot hu hb) (actionBRoot hu hA hB ha he) (homotopyVRoot hu hh))
  exact ((compositeTyped hu hA hB ha he hb hh).identitySub (homotopyFixedTyped hu hA hB ha he hb hh) hu.root).transitive
    (Equal.identity
      (((heu.substitute (baseTyped hu)).identitySub (hb.substitute (baseTyped hu)) hu.root).transitive
        (Equal.identity (baseTypeRoot hu hB) (baseTermRoot hu heu) (baseTermRoot hu hb)))
      hc (baseTermRoot hu (homotopyUTyped hu hA hB ha he hb hh)))

abbrev branch (Γ X A B u a e b h : Expression V) :=
  PathGroupoid.leftUnit Γ B (imageU Γ X A u a e) b (homotopyU Γ X u h)
private abbrev square (Γ X A B u a e b h : Expression V) :=
  basedJ X u (squareTy Γ X A B u a e b h) (branch Γ X A B u a e b h)

private def squareTerm : Tm (Ω := Ω) (path X u) (squareTy Γ X A B u a e b h) (square Γ X A B u a e b h) :=
  hu.basedJ (squareTyped hu hA hB ha he hb hh)
    ((PathGroupoid.leftUnitTyped (Tm.ordinaryApply hB he (Tm.ordinaryApply hA ha hu)) hb
      (homotopyUTyped hu hA hB ha he hb hh)).convert (squareRoot hu hA hB ha he hb hh).symmetric)

private def squareBeta : Equal (Ω := Ω) (subTm (square Γ X A B u a e b h) (root X u)) (branch Γ X A B u a e b h) :=
  hu.basedJBeta (squareTyped hu hA hB ha he hb hh)
    ((PathGroupoid.leftUnitTyped (Tm.ordinaryApply hB he (Tm.ordinaryApply hA ha hu)) hb
      (homotopyUTyped hu hA hB ha he hb hh)).convert (squareRoot hu hA hB ha he hb hh).symmetric)

variable (hv : Tm (Ω := Ω) Γ X v) (hs : Tm (Ω := Ω) Γ (identity X u v) s)

private def baseEndpoint : Equal (Ω := Ω) (comp (base Γ X u) (endpoint Γ X u v s)) (identitySub Γ) :=
  (hu.family.weaken.assoc hu.pathProjection (hu.endpoint hv hs)).transitive
    ((Equal.comp (.reflexive _) (hu.endpointProjection hv hs)).transitive hv.sectionWeaken)
private def movingAEndpoint : Equal (Ω := Ω) (subTm (movingA Γ X u a) (endpoint Γ X u v s)) (atU Γ X v a) :=
  (ha.subComp hu.pathProjection (hu.endpoint hv hs)).transitive (Equal.subTm (.reflexive _) (hu.endpointProjection hv hs))
private def baseTypeEndpoint (hC : Ty (Ω := Ω) Γ B) : Equal (Ω := Ω) (subTy (subTy B (base Γ X u)) (endpoint Γ X u v s)) B :=
  (hC.subComp (baseTyped hu) (hu.endpoint hv hs)).transitive
    ((Equal.subTy (.reflexive _) (baseEndpoint hu hv hs)).transitive hC.subId)
private def baseTermEndpoint {C t : Expression V} (ht : Tm (Ω := Ω) Γ C t) :
    Equal (Ω := Ω) (subTm (subTm t (base Γ X u)) (endpoint Γ X u v s)) t :=
  (ht.subComp (baseTyped hu) (hu.endpoint hv hs)).transitive
    ((Equal.subTm (.reflexive _) (baseEndpoint hu hv hs)).transitive ht.subId)

private def mapAEndpoint : Equal (Ω := Ω) (comp (mapA Γ X A u a) (endpoint Γ X u v s))
    (endpoint Γ A (atU Γ X u a) (atU Γ X v a) (ordinaryAp Γ X A u v s a)) := by
  have hAt := Tm.ordinaryApply hA ha hu
  have hρ := baseTyped hu
  have hy := movingATyped hu hA ha
  have hp := actionATyped hu hA ha
  have hpair := Sub.pair hA hρ hy
  have hpTy : Equal (Ω := Ω) (subTy (pathFamily Γ A (atU Γ X u a)) (pair A (base Γ X u) (movingA Γ X u a)))
      (identity (subTy A (base Γ X u)) (subTm (atU Γ X u a) (base Γ X u)) (movingA Γ X u a)) :=
    ((hAt.substitute hA.weaken).identitySub hA.generic hpair).transitive
      (Equal.identity
        ((hA.subComp hA.weaken hpair).transitive (Equal.subTy (.reflexive _) (hA.weakenPair hρ hy)))
        ((hAt.subComp hA.weaken hpair).transitive (Equal.subTm (.reflexive _) (hA.weakenPair hρ hy)))
        (hA.variablePair hρ hy))
  exact (hAt.pathFamily.pairComp hpair (hp.convert hpTy.symmetric) (hu.endpoint hv hs)).transitive
    (Equal.pair (.reflexive _)
      ((hA.pairComp hρ hy (hu.endpoint hv hs)).transitive
        (Equal.pair (.reflexive _) (baseEndpoint hu hv hs) (movingAEndpoint hu ha hv hs))) (.reflexive _))

private def actionBEndpoint : Equal (Ω := Ω) (subTm (actionB Γ X A B u a e) (endpoint Γ X u v s))
    (ordinaryAp Γ A B (atU Γ X u a) (atU Γ X v a) (ordinaryAp Γ X A u v s a) e) := by
  have hAt := Tm.ordinaryApply hA ha hu
  have hj := hAt.basedJ (Tm.ordinaryApMotive hB he hAt) (Tm.ordinaryApBranch hB he hAt)
  exact (hj.subComp (mapATyped hu hA ha) (hu.endpoint hv hs)).transitive
    (Equal.subTm (.reflexive _) (mapAEndpoint hu hA ha hv hs))

private def imageVEndpoint : Equal (Ω := Ω) (subTm (imageV Γ X A u a e) (endpoint Γ X u v s)) (imageU Γ X A v a e) :=
  (applyUnderSub hA he (baseTyped hu) (movingATyped hu hA ha) (hu.endpoint hv hs)).transitive
    (Equal.subTm (.reflexive _) (Equal.pair (.reflexive _) (baseEndpoint hu hv hs) (movingAEndpoint hu ha hv hs)))
private def homotopyVEndpoint : Equal (Ω := Ω) (subTm (homotopyV Γ X u h) (endpoint Γ X u v s)) (homotopyU Γ X v h) :=
  (hh.subComp hu.pathProjection (hu.endpoint hv hs)).transitive (Equal.subTm (.reflexive _) (hu.endpointProjection hv hs))

abbrev squareAtTy (Γ X A B u v s a e b h : Expression V) :=
  identity (identity B (imageU Γ X A u a e) b)
    (concat Γ B (imageU Γ X A u a e) (imageU Γ X A v a e) b
      (ordinaryAp Γ A B (atU Γ X u a) (atU Γ X v a) (ordinaryAp Γ X A u v s a) e)
      (homotopyU Γ X v h)) (homotopyU Γ X u h)

private def squareEndpoint : Equal (Ω := Ω) (subTy (squareTy Γ X A B u a e b h) (endpoint Γ X u v s))
    (squareAtTy Γ X A B u v s a e b h) := by
  have heu := Tm.ordinaryApply hB he (Tm.ordinaryApply hA ha hu)
  have hev := applyUnderTyped hA hB he (baseTyped hu) (movingATyped hu hA ha)
  have hp := actionBTyped hu hA hB ha he
  have hq := homotopyVTyped hu hA hB ha he hb hh
  have hc := (Tm.concatSub (heu.substitute (baseTyped hu)) hev (hb.substitute (baseTyped hu)) hp hq (hu.endpoint hv hs)).transitive
    (Equal.concat (.reflexive _) (baseTypeEndpoint hu hv hs hB) (baseTermEndpoint hu hv hs heu) (imageVEndpoint hu hA ha he hv hs)
      (baseTermEndpoint hu hv hs hb) (actionBEndpoint hu hA hB ha he hv hs) (homotopyVEndpoint hu hh hv hs))
  exact ((compositeTyped hu hA hB ha he hb hh).identitySub (homotopyFixedTyped hu hA hB ha he hb hh) (hu.endpoint hv hs)).transitive
    (Equal.identity
      (((heu.substitute (baseTyped hu)).identitySub (hb.substitute (baseTyped hu)) (hu.endpoint hv hs)).transitive
        (Equal.identity (baseTypeEndpoint hu hv hs hB) (baseTermEndpoint hu hv hs heu) (baseTermEndpoint hu hv hs hb)))
      hc (baseTermEndpoint hu hv hs (homotopyUTyped hu hA hB ha he hb hh)))

abbrev squareAt (Γ X A B u v s a e b h : Expression V) := subTm (square Γ X A B u a e b h) (endpoint Γ X u v s)
def squareAtTerm : Tm (Ω := Ω) Γ (squareAtTy Γ X A B u v s a e b h) (squareAt Γ X A B u v s a e b h) :=
  ((squareTerm hu hA hB ha he hb hh).substitute (hu.endpoint hv hs)).convert (squareEndpoint hu hA hB ha he hb hh hv hs)
def squareAtRefl : Equal (Ω := Ω) (squareAt Γ X A B u u (reflexivity X u) a e b h) (branch Γ X A B u a e b h) :=
  (Equal.subTm (.reflexive _) hu.rootDef.symmetric).transitive (squareBeta hu hA hB ha he hb hh)

end SquareKit.Internal.DependentJudgments.Contextual.FiberSquare
