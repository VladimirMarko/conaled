import SquareKit.Internal.DependentJudgments.LiftFunctoriality
import SquareKit.Internal.DependentJudgments.OrdinaryActionSource

/-! Path reversal and its cancellation witness, derived in the contextual source. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Contextual.PathGroupoid
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A x y p σ : Expression V}

abbrev reverseFamily (Γ A x : Expression V) :=
  identity (subTy A (weaken Γ A)) (generic Γ A) (subTm x (weaken Γ A))
abbrev reverse (Γ A x y p : Expression V) :=
  transport Γ A (reverseFamily Γ A x) x y p (reflexivity A x)

def reverseAt (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y) :
    Equal (Ω := Ω) (subTy (reverseFamily Γ A x) (sectionSub Γ A y)) (identity A y x) :=
  (hx.family.generic.identitySub (hx.substitute hx.family.weaken) hy.section).transitive
    (Equal.identity (hx.family.weakenSection hy) hy.sectionGeneric (hx.weakenSection hy))

def reverseTyped (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Tm (Ω := Ω) Γ (identity A y x) (reverse Γ A x y p) :=
  (Tm.transport (hx.family.generic.identity (hx.substitute hx.family.weaken)) hx hy hp
    (hx.reflexivity.convert (reverseAt hx hx).symmetric)).convert (reverseAt hx hy)

def reverseRefl (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (reverse Γ A x x (reflexivity A x)) (reflexivity A x) :=
  Tm.transportRefl (hx.family.generic.identity (hx.substitute hx.family.weaken)) hx
    (hx.reflexivity.convert (reverseAt hx hx).symmetric)

private def reverseFamilyLift (hx : Tm (Ω := Ω) Γ A x) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Equal (Ω := Ω) (subTy (reverseFamily Γ A x) (lift Δ A σ))
      (reverseFamily Δ (subTy A σ) (subTm x σ)) :=
  (hx.family.generic.identitySub (hx.substitute hx.family.weaken) (hs.lift hx.family)).transitive
    (Equal.identity
      (((hx.family.subComp hx.family.weaken (hs.lift hx.family)).transitive
        (Equal.subTy (.reflexive _) (hs.liftWeaken hx.family))).transitive
        (hx.family.subComp hs (hx.family.substitute hs).weaken).symmetric)
      (hs.liftGeneric hx.family)
      (((hx.subComp hx.family.weaken (hs.lift hx.family)).transitive
        (Equal.subTm (.reflexive _) (hs.liftWeaken hx.family))).transitive
        (hx.subComp hs (hx.family.substitute hs).weaken).symmetric))

def reverseSub (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Equal (Ω := Ω) (subTm (reverse Γ A x y p) σ)
      (reverse Δ (subTy A σ) (subTm x σ) (subTm y σ) (subTm p σ)) :=
  (Tm.transportSub (hx.family.generic.identity (hx.substitute hx.family.weaken)) hx hy hp
    (hx.reflexivity.convert (reverseAt hx hx).symmetric) hs).transitive
    (Equal.transport (.reflexive _) (.reflexive _) (reverseFamilyLift hx hs)
      (.reflexive _) (.reflexive _) (.reflexive _) (hx.reflSub hs))

private def reverseCongr {A' x' y' p' : Expression V}
    (hA : Equal (Ω := Ω) A A') (hx : Equal (Ω := Ω) x x')
    (hy : Equal (Ω := Ω) y y') (hp : Equal (Ω := Ω) p p') :
    Equal (Ω := Ω) (reverse Γ A x y p) (reverse Γ A' x' y' p') :=
  Equal.transport (.reflexive _) hA
    (Equal.identity (Equal.subTy hA (Equal.weaken (.reflexive _) hA))
      (Equal.generic (.reflexive _) hA) (Equal.subTm hx (Equal.weaken (.reflexive _) hA)))
    hx hy hp (Equal.reflexivity hA hx)

private abbrev pathProjection (Γ A x : Expression V) := weaken (extend Γ A) (pathFamily Γ A x)
namespace Frame
abbrev pathType (Γ A x : Expression V) := subTy (subTy A (weaken Γ A)) (pathProjection Γ A x)
abbrev fixed (Γ A x : Expression V) := subTm (subTm x (weaken Γ A)) (pathProjection Γ A x)
abbrev moving (Γ A x : Expression V) := subTm (generic Γ A) (pathProjection Γ A x)
abbrev pathProof (Γ A x : Expression V) := generic (extend Γ A) (pathFamily Γ A x)
variable (hx : Tm (Ω := Ω) Γ A x)
def fixedTyped : Tm (Ω := Ω) (path A x) (pathType Γ A x) (fixed Γ A x) :=
  (hx.substitute hx.family.weaken).substitute hx.pathProjection
def movingTyped : Tm (Ω := Ω) (path A x) (pathType Γ A x) (moving Γ A x) :=
  hx.family.generic.substitute hx.pathProjection
def pathProofTyped : Tm (Ω := Ω) (path A x) (identity (pathType Γ A x) (fixed Γ A x) (moving Γ A x)) (pathProof Γ A x) :=
  (hx.pathFamily.generic.recontext hx.pathDef.symmetric).convert
    ((hx.substitute hx.family.weaken).identitySub hx.family.generic hx.pathProjection)
def pathProofRoot : Equal (Ω := Ω) (subTm (pathProof Γ A x) (root A x)) (reflexivity A x) :=
  (Equal.subTm (.reflexive _) hx.rootDef).transitive
    (hx.pathFamily.variablePair hx.section (hx.reflexivity.convert (hx.pathFamilySection hx).symmetric))
def pathTypeRoot : Equal (Ω := Ω) (subTy (pathType Γ A x) (root A x)) A :=
  ((hx.family.substitute hx.family.weaken).subComp hx.pathProjection hx.root).transitive
    ((Equal.subTy (.reflexive _) hx.rootProjection).transitive (hx.family.weakenSection hx))
def fixedRoot : Equal (Ω := Ω) (subTm (fixed Γ A x) (root A x)) x :=
  ((hx.substitute hx.family.weaken).subComp hx.pathProjection hx.root).transitive
    ((Equal.subTm (.reflexive _) hx.rootProjection).transitive (hx.weakenSection hx))
def movingRoot : Equal (Ω := Ω) (subTm (moving Γ A x) (root A x)) x :=
  (hx.family.generic.subComp hx.pathProjection hx.root).transitive
    ((Equal.subTm (.reflexive _) hx.rootProjection).transitive hx.sectionGeneric)
end Frame

abbrev cancelLeftComposite (Γ A x : Expression V) :=
  concat (path A x) (Frame.pathType Γ A x) (Frame.moving Γ A x)
    (Frame.fixed Γ A x) (Frame.moving Γ A x)
    (reverse (path A x) (Frame.pathType Γ A x) (Frame.fixed Γ A x)
      (Frame.moving Γ A x) (Frame.pathProof Γ A x))
    (Frame.pathProof Γ A x)
abbrev cancelLeftReflexivity (Γ A x : Expression V) :=
  reflexivity (Frame.pathType Γ A x) (Frame.moving Γ A x)
abbrev cancelLeftMotive (Γ A x : Expression V) :=
  identity (identity (Frame.pathType Γ A x) (Frame.moving Γ A x) (Frame.moving Γ A x))
    (cancelLeftComposite Γ A x) (cancelLeftReflexivity Γ A x)

private def cancelLeftCompositeTyped (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) (path A x)
      (identity (Frame.pathType Γ A x) (Frame.moving Γ A x) (Frame.moving Γ A x))
      (cancelLeftComposite Γ A x) :=
  Tm.concat (Frame.movingTyped hx) (Frame.fixedTyped hx) (Frame.movingTyped hx)
    (reverseTyped (Frame.fixedTyped hx) (Frame.movingTyped hx) (Frame.pathProofTyped hx))
    (Frame.pathProofTyped hx)
private def reverseRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω)
      (subTm (reverse (path A x) (Frame.pathType Γ A x) (Frame.fixed Γ A x)
        (Frame.moving Γ A x) (Frame.pathProof Γ A x)) (root A x))
      (reflexivity A x) :=
  (reverseSub (Frame.fixedTyped hx) (Frame.movingTyped hx) (Frame.pathProofTyped hx) hx.root).transitive
    ((reverseCongr (Frame.pathTypeRoot hx) (Frame.fixedRoot hx)
      (Frame.movingRoot hx) (Frame.pathProofRoot hx)).transitive (reverseRefl hx))
private def cancelLeftCompositeRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTm (cancelLeftComposite Γ A x) (root A x)) (reflexivity A x) :=
  (Tm.concatSub (Frame.movingTyped hx) (Frame.fixedTyped hx) (Frame.movingTyped hx)
    (reverseTyped (Frame.fixedTyped hx) (Frame.movingTyped hx) (Frame.pathProofTyped hx))
    (Frame.pathProofTyped hx) hx.root).transitive
    ((Equal.concat (.reflexive _) (Frame.pathTypeRoot hx) (Frame.movingRoot hx)
      (Frame.fixedRoot hx) (Frame.movingRoot hx) (reverseRoot hx) (Frame.pathProofRoot hx)).transitive
      (Tm.concatReflRight hx hx hx.reflexivity))
private def cancelLeftReflexivityRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTm (cancelLeftReflexivity Γ A x) (root A x)) (reflexivity A x) :=
  ((Frame.movingTyped hx).reflSub hx.root).transitive
    (Equal.reflexivity (Frame.pathTypeRoot hx) (Frame.movingRoot hx))
private def cancelLeftMotiveRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTy (cancelLeftMotive Γ A x) (root A x))
      (identity (identity A x x) (reflexivity A x) (reflexivity A x)) :=
  ((cancelLeftCompositeTyped hx).identitySub (Frame.movingTyped hx).reflexivity hx.root).transitive
    (Equal.identity
      (((Frame.movingTyped hx).identitySub (Frame.movingTyped hx) hx.root).transitive
        (Equal.identity (Frame.pathTypeRoot hx) (Frame.movingRoot hx) (Frame.movingRoot hx)))
      (cancelLeftCompositeRoot hx) (cancelLeftReflexivityRoot hx))

abbrev cancelLeftGeneric (Γ A x : Expression V) :=
  basedJ A x (cancelLeftMotive Γ A x) (reflexivity (identity A x x) (reflexivity A x))

def cancelLeftGenericTyped (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) (path A x) (cancelLeftMotive Γ A x) (cancelLeftGeneric Γ A x) :=
  hx.basedJ ((cancelLeftCompositeTyped hx).identity (Frame.movingTyped hx).reflexivity)
    (hx.reflexivity.reflexivity.convert (cancelLeftMotiveRoot hx).symmetric)

namespace Frame
variable (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
  (hp : Tm (Ω := Ω) Γ (identity A x y) p)
def pathTypeEndpoint : Equal (Ω := Ω) (subTy (pathType Γ A x) (endpoint Γ A x y p)) A :=
  ((hx.family.substitute hx.family.weaken).subComp hx.pathProjection (hx.endpoint hy hp)).transitive
    ((Equal.subTy (.reflexive _) (hx.endpointProjection hy hp)).transitive (hx.family.weakenSection hy))
def fixedEndpoint : Equal (Ω := Ω) (subTm (fixed Γ A x) (endpoint Γ A x y p)) x :=
  ((hx.substitute hx.family.weaken).subComp hx.pathProjection (hx.endpoint hy hp)).transitive
    ((Equal.subTm (.reflexive _) (hx.endpointProjection hy hp)).transitive (hx.weakenSection hy))
def movingEndpoint : Equal (Ω := Ω) (subTm (moving Γ A x) (endpoint Γ A x y p)) y :=
  (hx.family.generic.subComp hx.pathProjection (hx.endpoint hy hp)).transitive
    ((Equal.subTm (.reflexive _) (hx.endpointProjection hy hp)).transitive hy.sectionGeneric)
def pathProofEndpoint : Equal (Ω := Ω) (subTm (pathProof Γ A x) (endpoint Γ A x y p)) p :=
  hx.pathFamily.variablePair hy.section (hp.convert (hx.pathFamilySection hy).symmetric)
end Frame

private def reverseEndpoint (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Equal (Ω := Ω)
      (subTm (reverse (path A x) (Frame.pathType Γ A x) (Frame.fixed Γ A x)
        (Frame.moving Γ A x) (Frame.pathProof Γ A x)) (endpoint Γ A x y p))
      (reverse Γ A x y p) :=
  (reverseSub (Frame.fixedTyped hx) (Frame.movingTyped hx) (Frame.pathProofTyped hx) (hx.endpoint hy hp)).transitive
    (reverseCongr (Frame.pathTypeEndpoint hx hy hp) (Frame.fixedEndpoint hx hy hp)
      (Frame.movingEndpoint hx hy hp) (Frame.pathProofEndpoint hx hy hp))
private def cancelLeftCompositeEndpoint (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Equal (Ω := Ω) (subTm (cancelLeftComposite Γ A x) (endpoint Γ A x y p))
      (concat Γ A y x y (reverse Γ A x y p) p) :=
  (Tm.concatSub (Frame.movingTyped hx) (Frame.fixedTyped hx) (Frame.movingTyped hx)
    (reverseTyped (Frame.fixedTyped hx) (Frame.movingTyped hx) (Frame.pathProofTyped hx))
    (Frame.pathProofTyped hx) (hx.endpoint hy hp)).transitive
    (Equal.concat (.reflexive _) (Frame.pathTypeEndpoint hx hy hp) (Frame.movingEndpoint hx hy hp)
      (Frame.fixedEndpoint hx hy hp) (Frame.movingEndpoint hx hy hp)
      (reverseEndpoint hx hy hp) (Frame.pathProofEndpoint hx hy hp))
private def cancelLeftReflexivityEndpoint (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Equal (Ω := Ω) (subTm (cancelLeftReflexivity Γ A x) (endpoint Γ A x y p)) (reflexivity A y) :=
  ((Frame.movingTyped hx).reflSub (hx.endpoint hy hp)).transitive
    (Equal.reflexivity (Frame.pathTypeEndpoint hx hy hp) (Frame.movingEndpoint hx hy hp))
private def cancelLeftMotiveEndpoint (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Equal (Ω := Ω) (subTy (cancelLeftMotive Γ A x) (endpoint Γ A x y p))
      (identity (identity A y y) (concat Γ A y x y (reverse Γ A x y p) p) (reflexivity A y)) :=
  ((cancelLeftCompositeTyped hx).identitySub (Frame.movingTyped hx).reflexivity (hx.endpoint hy hp)).transitive
    (Equal.identity
      (((Frame.movingTyped hx).identitySub (Frame.movingTyped hx) (hx.endpoint hy hp)).transitive
        (Equal.identity (Frame.pathTypeEndpoint hx hy hp) (Frame.movingEndpoint hx hy hp) (Frame.movingEndpoint hx hy hp)))
      (cancelLeftCompositeEndpoint hx hy hp) (cancelLeftReflexivityEndpoint hx hy hp))

abbrev cancelLeft (Γ A x y p : Expression V) := subTm (cancelLeftGeneric Γ A x) (endpoint Γ A x y p)

/-- Cancellation is an identity term, without reflecting paths into judgmental equality. -/
def cancelLeftTyped (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Tm (Ω := Ω) Γ
      (identity (identity A y y) (concat Γ A y x y (reverse Γ A x y p) p) (reflexivity A y))
      (cancelLeft Γ A x y p) :=
  ((cancelLeftGenericTyped hx).substitute (hx.endpoint hy hp)).convert (cancelLeftMotiveEndpoint hx hy hp)

def cancelLeftRefl (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (cancelLeft Γ A x x (reflexivity A x)) (reflexivity (identity A x x) (reflexivity A x)) :=
  (Equal.subTm (.reflexive _) hx.rootDef.symmetric).transitive
    (hx.basedJBeta ((cancelLeftCompositeTyped hx).identity (Frame.movingTyped hx).reflexivity)
      (hx.reflexivity.reflexivity.convert (cancelLeftMotiveRoot hx).symmetric))

section ContractiblePaths
variable {k : Expression V}
variable (hx : Tm (Ω := Ω) Γ A x) (hk : Tm (Ω := Ω) (extend Γ A) (pathFamily Γ A x) k)

abbrev contractionAtCenter (Γ A x k : Expression V) := subTm k (sectionSub Γ A x)
abbrev normalizedContraction (Γ A x k : Expression V) :=
  concat (extend Γ A) (subTy A (weaken Γ A)) (subTm x (weaken Γ A)) (subTm x (weaken Γ A))
    (generic Γ A) (subTm (reverse Γ A x x (contractionAtCenter Γ A x k)) (weaken Γ A)) k
private def contractionAtCenterTyped :
    Tm (Ω := Ω) Γ (identity A x x) (contractionAtCenter Γ A x k) :=
  (hk.substitute hx.section).convert (hx.pathFamilySection hx)

def normalizedContractionTyped : Tm (Ω := Ω) (extend Γ A) (pathFamily Γ A x) (normalizedContraction Γ A x k) :=
  Tm.concat (hx.substitute hx.family.weaken) (hx.substitute hx.family.weaken) hx.family.generic
    (((reverseTyped hx hx (contractionAtCenterTyped hx hk)).substitute hx.family.weaken).convert
      (hx.identitySub hx hx.family.weaken)) hk

private def normalizedContractionAtCenter : Equal (Ω := Ω)
    (subTm (normalizedContraction Γ A x k) (sectionSub Γ A x))
      (concat Γ A x x x (reverse Γ A x x (contractionAtCenter Γ A x k)) (contractionAtCenter Γ A x k)) :=
  (Tm.concatSub (hx.substitute hx.family.weaken) (hx.substitute hx.family.weaken) hx.family.generic
    (((reverseTyped hx hx (contractionAtCenterTyped hx hk)).substitute hx.family.weaken).convert
      (hx.identitySub hx hx.family.weaken)) hk hx.section).transitive
    (Equal.concat (.reflexive _) (hx.family.weakenSection hx) (hx.weakenSection hx) (hx.weakenSection hx)
      hx.sectionGeneric ((reverseTyped hx hx (contractionAtCenterTyped hx hk)).weakenSection hx) (.reflexive _))

abbrev normalizedAtPath (Γ A x k : Expression V) := subTm (normalizedContraction Γ A x k) (pathProjection Γ A x)
abbrev contractionMotive (Γ A x k : Expression V) :=
  identity (identity (Frame.pathType Γ A x) (Frame.fixed Γ A x) (Frame.moving Γ A x))
    (normalizedAtPath Γ A x k) (Frame.pathProof Γ A x)

private def normalizedAtPathTyped : Tm (Ω := Ω) (path A x)
    (identity (Frame.pathType Γ A x) (Frame.fixed Γ A x) (Frame.moving Γ A x)) (normalizedAtPath Γ A x k) :=
  ((normalizedContractionTyped hx hk).substitute hx.pathProjection).convert
    ((hx.substitute hx.family.weaken).identitySub hx.family.generic hx.pathProjection)
private def normalizedAtPathRoot : Equal (Ω := Ω) (subTm (normalizedAtPath Γ A x k) (root A x))
    (concat Γ A x x x (reverse Γ A x x (contractionAtCenter Γ A x k)) (contractionAtCenter Γ A x k)) :=
  ((normalizedContractionTyped hx hk).subComp hx.pathProjection hx.root).transitive
    ((Equal.subTm (.reflexive _) hx.rootProjection).transitive (normalizedContractionAtCenter hx hk))
private def contractionMotiveRoot : Equal (Ω := Ω) (subTy (contractionMotive Γ A x k) (root A x))
    (identity (identity A x x)
      (concat Γ A x x x (reverse Γ A x x (contractionAtCenter Γ A x k)) (contractionAtCenter Γ A x k))
      (reflexivity A x)) :=
  ((normalizedAtPathTyped hx hk).identitySub (Frame.pathProofTyped hx) hx.root).transitive
    (Equal.identity
      (((Frame.fixedTyped hx).identitySub (Frame.movingTyped hx) hx.root).transitive
        (Equal.identity (Frame.pathTypeRoot hx) (Frame.fixedRoot hx) (Frame.movingRoot hx)))
      (normalizedAtPathRoot hx hk) (Frame.pathProofRoot hx))

abbrev pathContractionGeneric (Γ A x k : Expression V) :=
  basedJ A x (contractionMotive Γ A x k) (cancelLeft Γ A x x (contractionAtCenter Γ A x k))

def pathContractionGenericTyped : Tm (Ω := Ω) (path A x) (contractionMotive Γ A x k) (pathContractionGeneric Γ A x k) :=
  hx.basedJ ((normalizedAtPathTyped hx hk).identity (Frame.pathProofTyped hx))
    ((cancelLeftTyped hx hx (contractionAtCenterTyped hx hk)).convert (contractionMotiveRoot hx hk).symmetric)

variable (hy : Tm (Ω := Ω) Γ A y) (hp : Tm (Ω := Ω) Γ (identity A x y) p)
abbrev chosenPath (Γ A x y k : Expression V) := subTm (normalizedContraction Γ A x k) (sectionSub Γ A y)
abbrev pathContraction (Γ A x y p k : Expression V) :=
  subTm (pathContractionGeneric Γ A x k) (endpoint Γ A x y p)

def chosenPathTyped : Tm (Ω := Ω) Γ (identity A x y) (chosenPath Γ A x y k) :=
  ((normalizedContractionTyped hx hk).substitute hy.section).convert (hx.pathFamilySection hy)

/-- A contraction of the family supplies a chosen path and a path from it to every
identity witness. No reflexivity equation is assumed for the input contraction. -/
def pathContractionTyped (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Tm (Ω := Ω) Γ (identity (identity A x y) (chosenPath Γ A x y k) p) (pathContraction Γ A x y p k) :=
  ((pathContractionGenericTyped hx hk).substitute (hx.endpoint hy hp)).convert
    (((normalizedAtPathTyped hx hk).identitySub (Frame.pathProofTyped hx) (hx.endpoint hy hp)).transitive
      (Equal.identity
        (((Frame.fixedTyped hx).identitySub (Frame.movingTyped hx) (hx.endpoint hy hp)).transitive
          (Equal.identity (Frame.pathTypeEndpoint hx hy hp) (Frame.fixedEndpoint hx hy hp) (Frame.movingEndpoint hx hy hp)))
        (((normalizedContractionTyped hx hk).subComp hx.pathProjection (hx.endpoint hy hp)).transitive
          (Equal.subTm (.reflexive _) (hx.endpointProjection hy hp)))
        (Frame.pathProofEndpoint hx hy hp)))
end ContractiblePaths

section PathUniqueness
variable {k q : Expression V}
variable (hx : Tm (Ω := Ω) Γ A x) (hk : Tm (Ω := Ω) (extend Γ A) (pathFamily Γ A x) k)
  (hy : Tm (Ω := Ω) Γ A y)
  (hp : Tm (Ω := Ω) Γ (identity A x y) p) (hq : Tm (Ω := Ω) Γ (identity A x y) q)
abbrev pathUniqueness (Γ A x y p q k : Expression V) :=
  concat Γ (identity A x y) p (chosenPath Γ A x y k) q
    (reverse Γ (identity A x y) (chosenPath Γ A x y k) p (pathContraction Γ A x y p k))
    (pathContraction Γ A x y q k)

def pathUniquenessTyped : Tm (Ω := Ω) Γ (identity (identity A x y) p q) (pathUniqueness Γ A x y p q k) :=
  Tm.concat hp (chosenPathTyped hx hk hy) hq
    (reverseTyped (chosenPathTyped hx hk hy) hp (pathContractionTyped hx hk hy hp))
    (pathContractionTyped hx hk hy hq)
end PathUniqueness

section Action
variable {C t : Expression V}
/-- Ordinary path action has the reflexive computation derived from its J recipe. -/
def ordinaryApRefl (hC : Ty (Ω := Ω) Γ C)
    (ht : Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) t) (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (ordinaryAp Γ A C x x (reflexivity A x) t) (reflexivity C (ordinaryApply Γ A x t)) :=
  (Equal.subTm (.reflexive _) hx.rootDef.symmetric).transitive
    (hx.basedJBeta (Tm.ordinaryApMotive hC ht hx) (Tm.ordinaryApBranch hC ht hx))
end Action

abbrev leftUnitComposite (Γ A x : Expression V) :=
  concat (path A x) (Frame.pathType Γ A x) (Frame.fixed Γ A x) (Frame.fixed Γ A x) (Frame.moving Γ A x)
    (reflexivity (Frame.pathType Γ A x) (Frame.fixed Γ A x)) (Frame.pathProof Γ A x)
abbrev leftUnitMotive (Γ A x : Expression V) :=
  identity (identity (Frame.pathType Γ A x) (Frame.fixed Γ A x) (Frame.moving Γ A x))
    (leftUnitComposite Γ A x) (Frame.pathProof Γ A x)
private def leftUnitCompositeTyped (hx : Tm (Ω := Ω) Γ A x) : Tm (Ω := Ω) (path A x)
    (identity (Frame.pathType Γ A x) (Frame.fixed Γ A x) (Frame.moving Γ A x)) (leftUnitComposite Γ A x) :=
  Tm.concat (Frame.fixedTyped hx) (Frame.fixedTyped hx) (Frame.movingTyped hx)
    (Frame.fixedTyped hx).reflexivity (Frame.pathProofTyped hx)
private def leftUnitCompositeRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTm (leftUnitComposite Γ A x) (root A x)) (reflexivity A x) :=
  (Tm.concatSub (Frame.fixedTyped hx) (Frame.fixedTyped hx) (Frame.movingTyped hx)
    (Frame.fixedTyped hx).reflexivity (Frame.pathProofTyped hx) hx.root).transitive
    ((Equal.concat (.reflexive _) (Frame.pathTypeRoot hx) (Frame.fixedRoot hx) (Frame.fixedRoot hx) (Frame.movingRoot hx)
      (((Frame.fixedTyped hx).reflSub hx.root).transitive (Equal.reflexivity (Frame.pathTypeRoot hx) (Frame.fixedRoot hx)))
      (Frame.pathProofRoot hx)).transitive (Tm.concatReflRight hx hx hx.reflexivity))
private def leftUnitMotiveRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTy (leftUnitMotive Γ A x) (root A x))
      (identity (identity A x x) (reflexivity A x) (reflexivity A x)) :=
  ((leftUnitCompositeTyped hx).identitySub (Frame.pathProofTyped hx) hx.root).transitive
    (Equal.identity
      (((Frame.fixedTyped hx).identitySub (Frame.movingTyped hx) hx.root).transitive
        (Equal.identity (Frame.pathTypeRoot hx) (Frame.fixedRoot hx) (Frame.movingRoot hx)))
      (leftUnitCompositeRoot hx) (Frame.pathProofRoot hx))
abbrev leftUnitGeneric (Γ A x : Expression V) :=
  basedJ A x (leftUnitMotive Γ A x) (reflexivity (identity A x x) (reflexivity A x))
private def leftUnitGenericTyped (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) (path A x) (leftUnitMotive Γ A x) (leftUnitGeneric Γ A x) :=
  hx.basedJ ((leftUnitCompositeTyped hx).identity (Frame.pathProofTyped hx))
    (hx.reflexivity.reflexivity.convert (leftUnitMotiveRoot hx).symmetric)
private def leftUnitCompositeEndpoint (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Equal (Ω := Ω) (subTm (leftUnitComposite Γ A x) (endpoint Γ A x y p))
      (concat Γ A x x y (reflexivity A x) p) :=
  (Tm.concatSub (Frame.fixedTyped hx) (Frame.fixedTyped hx) (Frame.movingTyped hx)
    (Frame.fixedTyped hx).reflexivity (Frame.pathProofTyped hx) (hx.endpoint hy hp)).transitive
    (Equal.concat (.reflexive _) (Frame.pathTypeEndpoint hx hy hp) (Frame.fixedEndpoint hx hy hp)
      (Frame.fixedEndpoint hx hy hp) (Frame.movingEndpoint hx hy hp)
      (((Frame.fixedTyped hx).reflSub (hx.endpoint hy hp)).transitive
        (Equal.reflexivity (Frame.pathTypeEndpoint hx hy hp) (Frame.fixedEndpoint hx hy hp)))
      (Frame.pathProofEndpoint hx hy hp))
abbrev leftUnit (Γ A x y p : Expression V) := subTm (leftUnitGeneric Γ A x) (endpoint Γ A x y p)

def leftUnitTyped (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (identity A x y) p) :
    Tm (Ω := Ω) Γ (identity (identity A x y) (concat Γ A x x y (reflexivity A x) p) p) (leftUnit Γ A x y p) :=
  ((leftUnitGenericTyped hx).substitute (hx.endpoint hy hp)).convert
    (((leftUnitCompositeTyped hx).identitySub (Frame.pathProofTyped hx) (hx.endpoint hy hp)).transitive
      (Equal.identity
        (((Frame.fixedTyped hx).identitySub (Frame.movingTyped hx) (hx.endpoint hy hp)).transitive
          (Equal.identity (Frame.pathTypeEndpoint hx hy hp) (Frame.fixedEndpoint hx hy hp) (Frame.movingEndpoint hx hy hp)))
        (leftUnitCompositeEndpoint hx hy hp) (Frame.pathProofEndpoint hx hy hp)))

def leftUnitRefl (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (leftUnit Γ A x x (reflexivity A x)) (reflexivity (identity A x x) (reflexivity A x)) :=
  (Equal.subTm (.reflexive _) hx.rootDef.symmetric).transitive
    (hx.basedJBeta ((leftUnitCompositeTyped hx).identity (Frame.pathProofTyped hx))
      (hx.reflexivity.reflexivity.convert (leftUnitMotiveRoot hx).symmetric))

end SquareKit.Internal.DependentJudgments.Contextual.PathGroupoid
