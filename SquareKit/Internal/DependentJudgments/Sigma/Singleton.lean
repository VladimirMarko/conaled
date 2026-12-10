import SquareKit.Internal.DependentJudgments.Sigma.PairPaths

/-! The identity singleton has a source contraction, derived by contextual J.
The contraction includes the path coordinate of each dependent pair. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)} {Γ A x : Expression V}

private def pathProof (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) (path A x) (subTy (Sigma.pathFamily Γ A x) (pathProjection Γ A x))
      (generic (extend Γ A) (Sigma.pathFamily Γ A x)) :=
  hx.pathFamily.generic.recontext hx.pathDef.symmetric

private def pathProofRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTm (generic (extend Γ A) (Sigma.pathFamily Γ A x)) (root A x)) (Sigma.reflexivity A x) :=
  (Equal.subTm (.reflexive _) hx.rootDef).transitive
    (hx.pathFamily.variablePair hx.section (hx.reflexivity.convert (hx.pathFamilySection hx).symmetric))

abbrev singletonType (Γ A x : Expression V) := sigma A (Sigma.pathFamily Γ A x)
abbrev singletonCenter (Γ A x : Expression V) := Sigma.pair Γ A (Sigma.pathFamily Γ A x) x (Sigma.reflexivity A x)
abbrev singletonLeft (Γ A x : Expression V) := subTm (singletonCenter Γ A x) (basePath Γ A x)
abbrev singletonRight (Γ A x : Expression V) :=
  packed Γ A (Sigma.pathFamily Γ A x) (pathProjection Γ A x) (generic (extend Γ A) (Sigma.pathFamily Γ A x))
abbrev singletonMotive (Γ A x : Expression V) :=
  identity (subTy (singletonType Γ A x) (basePath Γ A x)) (singletonLeft Γ A x) (singletonRight Γ A x)

private def singletonCenterTyped (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) Γ (singletonType Γ A x) (singletonCenter Γ A x) :=
  Tm.pair hx.family hx.pathFamily hx (hx.reflexivity.convert (hx.pathFamilySection hx).symmetric)
private def basePathTyped (hx : Tm (Ω := Ω) Γ A x) : Sub (Ω := Ω) (path A x) Γ (basePath Γ A x) :=
  hx.family.weaken.comp hx.pathProjection
private def singletonLeftTyped (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) (path A x) (subTy (singletonType Γ A x) (basePath Γ A x)) (singletonLeft Γ A x) :=
  (singletonCenterTyped hx).substitute (basePathTyped hx)
private def singletonRightTyped (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) (path A x) (subTy (singletonType Γ A x) (basePath Γ A x)) (singletonRight Γ A x) :=
  Tm.packed hx.family hx.pathFamily hx.pathProjection (pathProof hx)
private def basePathAtRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (comp (basePath Γ A x) (root A x)) (identitySub Γ) :=
  (Sub.assoc hx.family.weaken hx.pathProjection hx.root).transitive
    ((Equal.comp (.reflexive _) hx.rootProjection).transitive hx.sectionWeaken)
private def singletonTypeRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTy (subTy (singletonType Γ A x) (basePath Γ A x)) (root A x)) (singletonType Γ A x) :=
  ((hx.family.sigma hx.pathFamily).subComp (basePathTyped hx) hx.root).transitive
    ((Equal.subTy (.reflexive _) (basePathAtRoot hx)).transitive (hx.family.sigma hx.pathFamily).subId)
private def singletonLeftRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTm (singletonLeft Γ A x) (root A x)) (singletonCenter Γ A x) :=
  ((singletonCenterTyped hx).subComp (basePathTyped hx) hx.root).transitive
    ((Equal.subTm (.reflexive _) (basePathAtRoot hx)).transitive (singletonCenterTyped hx).subId)
private def singletonRightRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTm (singletonRight Γ A x) (root A x)) (singletonCenter Γ A x) :=
  (Tm.packedSub hx.family hx.pathFamily hx.pathProjection (pathProof hx) hx.root).transitive
    (Equal.subTm (.reflexive _) (Equal.comp (.reflexive _)
      (Equal.pairSub (.reflexive _) hx.rootProjection (pathProofRoot hx))))
private def singletonMotiveRoot (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω) (subTy (singletonMotive Γ A x) (root A x))
      (identity (singletonType Γ A x) (singletonCenter Γ A x) (singletonCenter Γ A x)) :=
  ((singletonLeftTyped hx).identitySub (singletonRightTyped hx) hx.root).transitive
    (Equal.identity (singletonTypeRoot hx) (singletonLeftRoot hx) (singletonRightRoot hx))

abbrev singletonContractionGeneric (Γ A x : Expression V) :=
  basedJ A x (singletonMotive Γ A x) (reflexivity (singletonType Γ A x) (singletonCenter Γ A x))

def Tm.singletonContractionGeneric (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) (path A x) (singletonMotive Γ A x) (Sigma.singletonContractionGeneric Γ A x) :=
  hx.basedJ ((singletonLeftTyped hx).identity (singletonRightTyped hx))
    ((singletonCenterTyped hx).reflexivity.convert (singletonMotiveRoot hx).symmetric)

section Endpoint
variable {y p : Expression V}
variable (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
  (hp : Tm (Ω := Ω) Γ (identity A x y) p)
private def basePathAtEndpoint : Equal (Ω := Ω)
    (comp (basePath Γ A x) (endpoint Γ A x y p)) (identitySub Γ) :=
  (Sub.assoc hx.family.weaken hx.pathProjection (hx.endpoint hy hp)).transitive
    ((Equal.comp (.reflexive _) (hx.endpointProjection hy hp)).transitive hy.sectionWeaken)
private def singletonTypeEndpoint : Equal (Ω := Ω)
    (subTy (subTy (singletonType Γ A x) (basePath Γ A x)) (endpoint Γ A x y p)) (singletonType Γ A x) :=
  ((hx.family.sigma hx.pathFamily).subComp (basePathTyped hx) (hx.endpoint hy hp)).transitive
    ((Equal.subTy (.reflexive _) (basePathAtEndpoint hx hy hp)).transitive (hx.family.sigma hx.pathFamily).subId)
private def singletonLeftEndpoint : Equal (Ω := Ω)
    (subTm (singletonLeft Γ A x) (endpoint Γ A x y p)) (singletonCenter Γ A x) :=
  ((singletonCenterTyped hx).subComp (basePathTyped hx) (hx.endpoint hy hp)).transitive
    ((Equal.subTm (.reflexive _) (basePathAtEndpoint hx hy hp)).transitive (singletonCenterTyped hx).subId)
private def singletonRightEndpoint : Equal (Ω := Ω)
    (subTm (singletonRight Γ A x) (endpoint Γ A x y p)) (Sigma.pair Γ A (Sigma.pathFamily Γ A x) y p) :=
  (Tm.packedSub hx.family hx.pathFamily hx.pathProjection (pathProof hx) (hx.endpoint hy hp)).transitive
    (Equal.subTm (.reflexive _) (Equal.comp (.reflexive _)
      (Equal.pairSub (.reflexive _) (hx.endpointProjection hy hp)
        (hx.pathFamily.variablePair hy.section (hp.convert (hx.pathFamilySection hy).symmetric)))))

abbrev singletonContractionPair (Γ A x y p : Expression V) :=
  subTm (singletonContractionGeneric Γ A x) (endpoint Γ A x y p)

def Tm.singletonContractionPair (hp : Tm (Ω := Ω) Γ (Sigma.identity A x y) p) : Tm (Ω := Ω) Γ
    (Sigma.identity (singletonType Γ A x) (singletonCenter Γ A x) (Sigma.pair Γ A (Sigma.pathFamily Γ A x) y p))
    (Sigma.singletonContractionPair Γ A x y p) :=
  ((hx.singletonContractionGeneric).substitute (hx.endpoint hy hp)).convert
    (((singletonLeftTyped hx).identitySub (singletonRightTyped hx) (hx.endpoint hy hp)).transitive
      (Equal.identity (singletonTypeEndpoint hx hy hp) (singletonLeftEndpoint hx hy hp) (singletonRightEndpoint hx hy hp)))
end Endpoint

abbrev singletonContraction (Γ A x z : Expression V) :=
  singletonContractionPair Γ A x (sigmaFirst Γ A (Sigma.pathFamily Γ A x) z) (sigmaSecond Γ A (Sigma.pathFamily Γ A x) z)

def Tm.singletonContraction {z : Expression V} (hx : Tm (Ω := Ω) Γ A x)
    (hz : Tm (Ω := Ω) Γ (singletonType Γ A x) z) :
    Tm (Ω := Ω) Γ (Sigma.identity (singletonType Γ A x) (singletonCenter Γ A x) z)
      (Sigma.singletonContraction Γ A x z) :=
  (Tm.singletonContractionPair hx (Tm.sigmaFirst hx.family hx.pathFamily hz)
    ((Tm.sigmaSecond hx.family hx.pathFamily hz).convert
      (hx.pathFamilySection (Tm.sigmaFirst hx.family hx.pathFamily hz)))).convert
    (Equal.identity (.reflexive _) (.reflexive _) (sigmaReconstruct hx.family hx.pathFamily hz))

end SquareKit.Internal.DependentJudgments.Sigma
