import SquareKit.Internal.DependentJudgments.Sigma.MapReindexing
import SquareKit.Internal.DependentJudgments.Sigma.PathMapComparison
import SquareKit.Internal.DependentJudgments.Sigma.Contractibility

/-! Path induction and transport for decoding the fiber of a path action. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
open GuardedTheory MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Sigma.Judgment V)}
variable {Γ Δ Θ A B C x y q p r e σ τ t : Expression V}

abbrev base (Γ A x : Expression V) := comp (weaken Γ A) (pathProjection Γ A x)
abbrev fixed (Γ A x : Expression V) := subTm x (base Γ A x)
abbrev moving (Γ A x : Expression V) := subTm (generic Γ A) (pathProjection Γ A x)
abbrev image (Γ A x e : Expression V) := subTm e (pathProjection Γ A x)
abbrev fixedImage (Γ A x e : Expression V) := subTm (ordinaryApply Γ A x e) (base Γ A x)
abbrev action (Γ A B x e : Expression V) := basedJ A x (ordinaryApMotive Γ A B x e) (ordinaryApBranch Γ A B x e)

variable (hx : Tm (Ω := Ω) Γ A x) (hB : Ty (Ω := Ω) Γ B)
  (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
def baseTyped : Sub (Ω := Ω) (path A x) Γ (base Γ A x) := hx.family.weaken.comp hx.pathProjection

def fixedTyped : Tm (Ω := Ω) (path A x) (subTy A (base Γ A x)) (fixed Γ A x) := hx.substitute (baseTyped hx)
def movingTyped : Tm (Ω := Ω) (path A x) (subTy A (base Γ A x)) (moving Γ A x) :=
  (hx.family.generic.substitute hx.pathProjection).convert (hx.family.subComp hx.family.weaken hx.pathProjection)
def imageTyped : Tm (Ω := Ω) (path A x) (subTy B (base Γ A x)) (image Γ A x e) :=
  (he.substitute hx.pathProjection).convert (hB.subComp hx.family.weaken hx.pathProjection)
def fixedImageTyped : Tm (Ω := Ω) (path A x) (subTy B (base Γ A x)) (fixedImage Γ A x e) :=
  (applyTyped hB he hx).substitute (baseTyped hx)

def baseRoot : Equal (Ω := Ω) (comp (base Γ A x) (root A x)) (identitySub Γ) :=
  (hx.family.weaken.assoc hx.pathProjection hx.root).transitive
    ((Equal.comp (.reflexive _) hx.rootProjection).transitive hx.sectionWeaken)
def baseTypeRoot (hC : Ty (Ω := Ω) Γ C) : Equal (Ω := Ω) (subTy (subTy C (base Γ A x)) (root A x)) C :=
  (hC.subComp (baseTyped hx) hx.root).transitive ((Equal.subTy (.reflexive _) (baseRoot hx)).transitive hC.subId)
def baseTermRoot (ht : Tm (Ω := Ω) Γ C t) : Equal (Ω := Ω) (subTm (subTm t (base Γ A x)) (root A x)) t :=
  (ht.subComp (baseTyped hx) hx.root).transitive ((Equal.subTm (.reflexive _) (baseRoot hx)).transitive ht.subId)
def movingRoot : Equal (Ω := Ω) (subTm (moving Γ A x) (root A x)) x :=
  (hx.family.generic.subComp hx.pathProjection hx.root).transitive
    ((Equal.subTm (.reflexive _) hx.rootProjection).transitive hx.sectionGeneric)
def imageRoot : Equal (Ω := Ω) (subTm (image Γ A x e) (root A x)) (ordinaryApply Γ A x e) :=
  (he.subComp hx.pathProjection hx.root).transitive (Equal.subTm (.reflexive _) hx.rootProjection)

def apMotiveTyped : Ty (Ω := Ω) (path A x) (ordinaryApMotive Γ A B x e) :=
  ((applyTyped hB he hx).substitute hx.family.weaken |>.substitute hx.pathProjection).identity
    (he.substitute hx.pathProjection)
def apMotiveRoot : Equal (Ω := Ω) (subTy (ordinaryApMotive Γ A B x e) (root A x))
    (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A x e)) := by
  have hei := applyTyped hB he hx
  have hleft := hei.substitute hx.family.weaken |>.substitute hx.pathProjection
  have hright := he.substitute hx.pathProjection
  have htype := ((hB.substitute hx.family.weaken).subComp hx.pathProjection hx.root).transitive
    ((Equal.subTy (.reflexive _) hx.rootProjection).transitive (hB.weakenSection hx))
  have hl := ((hei.substitute hx.family.weaken).subComp hx.pathProjection hx.root).transitive
    ((Equal.subTm (.reflexive _) hx.rootProjection).transitive (hei.weakenSection hx))
  exact (hleft.identitySub hright hx.root).transitive (Equal.identity htype hl (imageRoot hx he))
def actionTyped : Tm (Ω := Ω) (path A x)
    (identity (subTy B (base Γ A x)) (fixedImage Γ A x e) (image Γ A x e)) (action Γ A B x e) :=
  (hx.basedJ (apMotiveTyped hx hB he) ((applyTyped hB he hx).reflexivity.convert (apMotiveRoot hx hB he).symmetric)).convert
    (Equal.identity (hB.subComp hx.family.weaken hx.pathProjection)
      ((applyTyped hB he hx).subComp hx.family.weaken hx.pathProjection) (.reflexive _))
def actionRoot : Equal (Ω := Ω) (subTm (action Γ A B x e) (root A x)) (reflexivity B (ordinaryApply Γ A x e)) :=
  hx.basedJBeta (apMotiveTyped hx hB he) ((applyTyped hB he hx).reflexivity.convert (apMotiveRoot hx hB he).symmetric)


def fixedImageApply : Equal (Ω := Ω)
    (ordinaryApply (path A x) (subTy A (base Γ A x)) (fixed Γ A x) (subTm e (lift (path A x) A (base Γ A x))))
    (fixedImage Γ A x e) := by
  have pull := applyPulled hx.family he (baseTyped hx) (fixedTyped hx)
  have sectionComp := (hx.family.pairComp hx.family.context.identity (hx.convert hx.family.subId.symmetric) (baseTyped hx)).transitive
    (Equal.pairSub (.reflexive _) (baseTyped hx).idLeft (.reflexive _))
  exact pull.transitive ((Equal.subTm (.reflexive _) sectionComp.symmetric).transitive (he.subComp hx.section (baseTyped hx)).symmetric)

def movingImageApply : Equal (Ω := Ω)
    (ordinaryApply (path A x) (subTy A (base Γ A x)) (moving Γ A x) (subTm e (lift (path A x) A (base Γ A x))))
    (image Γ A x e) :=
  (applyPulled hx.family he (baseTyped hx) (movingTyped hx)).transitive
    (Equal.subTm (.reflexive _) (hx.family.pairEta hx.pathProjection))

def fiberAt (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hi : Tm (Ω := Ω) Γ B t) (ha : Tm (Ω := Ω) Γ A y) :
    Equal (Ω := Ω) (subTy (InjectiveFiber.fiberBody Γ A B e t) (sectionSub Γ A y))
      (identity B (ordinaryApply Γ A y e) t) :=
  (he.identitySub (hi.substitute hA.weaken) ha.section).transitive
    (Equal.identity (hB.weakenSection ha) (.reflexive _) (hi.weakenSection ha))

abbrev ar (Γ A x : Expression V) := subTy A (base Γ A x)
abbrev br (Γ A B x : Expression V) := subTy B (base Γ A x)
abbrev er (Γ A x e : Expression V) := subTm e (lift (path A x) A (base Γ A x))
abbrev body (Γ A B x e : Expression V) := InjectiveFiber.fiberBody (path A x) (ar Γ A x) (br Γ A B x) (er Γ A x e) (image Γ A x e)
abbrev fiber (Γ A B x e : Expression V) := sigma (ar Γ A x) (body Γ A B x e)
abbrev left (Γ A B x e : Expression V) := Sigma.pair (path A x) (ar Γ A x) (body Γ A B x e) (fixed Γ A x) (action Γ A B x e)
abbrev rightProof (Γ A B x e : Expression V) := reflexivity (br Γ A B x) (image Γ A x e)
abbrev right (Γ A B x e : Expression V) := Sigma.pair (path A x) (ar Γ A x) (body Γ A B x e) (moving Γ A x) (rightProof Γ A B x e)
abbrev motive (Γ A B x e : Expression V) := identity (fiber Γ A B x e) (left Γ A B x e) (right Γ A B x e)

def arTyped : Ty (Ω := Ω) (path A x) (ar Γ A x) := hx.family.substitute (baseTyped hx)
def brTyped : Ty (Ω := Ω) (path A x) (br Γ A B x) := hB.substitute (baseTyped hx)
def erTyped : Tm (Ω := Ω) (extend (path A x) (ar Γ A x)) (subTy (br Γ A B x) (weaken (path A x) (ar Γ A x))) (er Γ A x e) :=
  FiberNormalization.pulledMapType hx.family hB he (baseTyped hx)
def bodyTyped : Ty (Ω := Ω) (extend (path A x) (ar Γ A x)) (body Γ A B x e) :=
  InjectiveFiber.fiberBodyType (arTyped hx) (brTyped hx hB) (erTyped hx hB he) (imageTyped hx hB he)
def leftProofTyped : Tm (Ω := Ω) (path A x)
    (subTy (body Γ A B x e) (sectionSub (path A x) (ar Γ A x) (fixed Γ A x))) (action Γ A B x e) :=
  ((actionTyped hx hB he).convert (Equal.identity (.reflexive _) (fixedImageApply hx he).symmetric (.reflexive _))).convert
    (fiberAt (arTyped hx) (brTyped hx hB) (erTyped hx hB he) (imageTyped hx hB he) (fixedTyped hx)).symmetric

def rightProofTyped : Tm (Ω := Ω) (path A x)
    (subTy (body Γ A B x e) (sectionSub (path A x) (ar Γ A x) (moving Γ A x))) (rightProof Γ A B x e) :=
  ((imageTyped hx hB he).reflexivity.convert (Equal.identity (.reflexive _) (movingImageApply hx he).symmetric (.reflexive _))).convert
    (fiberAt (arTyped hx) (brTyped hx hB) (erTyped hx hB he) (imageTyped hx hB he) (movingTyped hx)).symmetric

def leftTyped : Tm (Ω := Ω) (path A x) (fiber Γ A B x e) (left Γ A B x e) :=
  Tm.pair (arTyped hx) (bodyTyped hx hB he) (fixedTyped hx) (leftProofTyped hx hB he)
def rightTyped : Tm (Ω := Ω) (path A x) (fiber Γ A B x e) (right Γ A B x e) :=
  Tm.pair (arTyped hx) (bodyTyped hx hB he) (movingTyped hx) (rightProofTyped hx hB he)

def rightProofRoot : Equal (Ω := Ω) (subTm (rightProof Γ A B x e) (root A x)) (reflexivity B (ordinaryApply Γ A x e)) :=
  (reflSub (imageTyped hx hB he) hx.root).transitive (eqRefl (baseTypeRoot hx hB) (imageRoot hx he))

def leftRightRoot : Equal (Ω := Ω) (subTm (left Γ A B x e) (root A x)) (subTm (right Γ A B x e) (root A x)) := by
  have hA := arTyped hx
  have hF := bodyTyped hx hB he
  have hl := fixedTyped hx
  have hr := movingTyped hx
  have hsection : Equal (Ω := Ω)
      (comp (sectionSub (path A x) (ar Γ A x) (fixed Γ A x)) (root A x))
      (comp (sectionSub (path A x) (ar Γ A x) (moving Γ A x)) (root A x)) :=
    (hA.pairComp hA.context.identity (hl.convert hA.subId.symmetric) hx.root).transitive
      ((Equal.pairSub (.reflexive _) (.reflexive _) ((baseTermRoot hx hx).transitive (movingRoot hx).symmetric)).transitive
        (hA.pairComp hA.context.identity (hr.convert hA.subId.symmetric) hx.root).symmetric)
  have hp := (actionRoot hx hB he).transitive (rightProofRoot hx hB he).symmetric
  exact (Tm.packedSub hA hF hl.section (leftProofTyped hx hB he) hx.root).transitive
    ((Equal.subTm (.reflexive _) (Equal.comp (.reflexive _) (Equal.pairSub (.reflexive _) hsection hp))).transitive
      (Tm.packedSub hA hF hr.section (rightProofTyped hx hB he) hx.root).symmetric)

abbrev branch (Γ A B x e : Expression V) := reflexivity (subTy (fiber Γ A B x e) (root A x)) (subTm (right Γ A B x e) (root A x))
abbrev diagonal (Γ A B x e : Expression V) := basedJ A x (motive Γ A B x e) (branch Γ A B x e)
def branchTyped : Tm (Ω := Ω) Γ (subTy (motive Γ A B x e) (root A x)) (branch Γ A B x e) :=
  (((rightTyped hx hB he).substitute hx.root).reflexivity.convert
    (Equal.identity (.reflexive _) (leftRightRoot hx hB he).symmetric (.reflexive _))).convert
    ((leftTyped hx hB he).identitySub (rightTyped hx hB he) hx.root).symmetric

def diagonalTyped : Tm (Ω := Ω) (path A x) (motive Γ A B x e) (diagonal Γ A B x e) :=
  hx.basedJ ((leftTyped hx hB he).identity (rightTyped hx hB he)) (branchTyped hx hB he)

def diagonalBeta : Equal (Ω := Ω) (subTm (diagonal Γ A B x e) (root A x)) (branch Γ A B x e) :=
  hx.basedJBeta ((leftTyped hx hB he).identity (rightTyped hx hB he)) (branchTyped hx hB he)


section Insertion
variable {a b u z l d P F : Expression V}
abbrev pointFiber (Γ A B a : Expression V) := subTy B (sectionSub Γ A a)
abbrev insert (Γ A B a : Expression V) :=
  packed Γ A B (comp (sectionSub Γ A a) (weaken Γ (pointFiber Γ A B a))) (generic Γ (pointFiber Γ A B a))

def eqPacked {σ' t' : Expression V} (hs : Equal (Ω := Ω) σ σ') (ht : Equal (Ω := Ω) t t') :
    Equal (Ω := Ω) (packed Γ A B σ t) (packed Γ A B σ' t') :=
  Equal.subTm (.reflexive _) (Equal.comp (.reflexive _) (Equal.pairSub (.reflexive _) hs ht))

variable (hA : Ty (Ω := Ω) Γ A) (hD : Ty (Ω := Ω) (extend Γ A) B) (ha : Tm (Ω := Ω) Γ A a)
def insertTyped : Tm (Ω := Ω) (extend Γ (pointFiber Γ A B a))
    (subTy (sigma A B) (weaken Γ (pointFiber Γ A B a))) (insert Γ A B a) := by
  have hP := hD.substitute ha.section
  have hv := hP.generic.convert (hD.subComp ha.section hP.weaken)
  have hσ := ha.section.comp hP.weaken
  have over := (hA.weaken.assoc ha.section hP.weaken).symmetric.transitive
    ((Equal.comp ha.sectionWeaken (.reflexive _)).transitive hP.weaken.idLeft)
  exact (Tm.packed hA hD hσ hv).convert (Equal.subTy (.reflexive _) over)

def insertAt (hb : Tm (Ω := Ω) Γ (pointFiber Γ A B a) b) :
    Equal (Ω := Ω) (ordinaryApply Γ (pointFiber Γ A B a) b (insert Γ A B a)) (Sigma.pair Γ A B a b) := by
  have hP := hD.substitute ha.section
  have hv := hP.generic.convert (hD.subComp ha.section hP.weaken)
  have hσ := ha.section.comp hP.weaken
  have hs := (ha.section.assoc hP.weaken hb.section).transitive
    ((Equal.comp (.reflexive _) hb.sectionWeaken).transitive ha.section.idRight)
  exact (Tm.packedSub hA hD hσ hv hb.section).transitive (eqPacked hs hb.sectionGeneric)

end Insertion

section Replace
variable {P F a b u z l d : Expression V}
abbrev replaceFamily (Γ P F l z : Expression V) :=
  identity (subTy F (weaken Γ P)) l (subTm z (weaken Γ P))
abbrev replace (Γ P F l z u p r d : Expression V) :=
  transport Γ P (replaceFamily Γ P F l z) u p r d
variable (hP : Ty (Ω := Ω) Γ P) (hF : Ty (Ω := Ω) Γ F)
    (hl : Tm (Ω := Ω) (extend Γ P) (subTy F (weaken Γ P)) l)
    (hz : Tm (Ω := Ω) Γ F z)
    (hu : Tm (Ω := Ω) Γ P u) (hp : Tm (Ω := Ω) Γ P p)
    (hr : Tm (Ω := Ω) Γ (identity P u p) r)
    (hd : Tm (Ω := Ω) Γ (identity F (ordinaryApply Γ P u l) z) d)

def replaceAt (hw : Tm (Ω := Ω) Γ P p) : Equal (Ω := Ω)
    (subTy (replaceFamily Γ P F l z) (sectionSub Γ P p))
    (identity F (ordinaryApply Γ P p l) z) :=
  (hl.identitySub (hz.substitute hP.weaken) hw.section).transitive
    (Equal.identity (hF.weakenSection hw) (.reflexive _) (hz.weakenSection hw))

def replaceTyped : Tm (Ω := Ω) Γ (identity F (ordinaryApply Γ P p l) z) (replace Γ P F l z u p r d) :=
  (Tm.transport (hl.identity (hz.substitute hP.weaken)) hu hp hr
    (hd.convert (replaceAt hP hF hl hz hu).symmetric)).convert (replaceAt hP hF hl hz hp)

def transportRefl {u : Expression V} (hD : Ty (Ω := Ω) (extend Γ A) B)
    (hx : Tm (Ω := Ω) Γ A x) (hu : Tm (Ω := Ω) Γ (subTy B (sectionSub Γ A x)) u) :
    Equal (Ω := Ω) (transport Γ A B x x (reflexivity A x) u) u :=
  (Equal.subTm (.reflexive _) hx.rootDef.symmetric).transitive (Tm.transportGenericRoot hD hx hu)

def replaceRefl : Equal (Ω := Ω) (replace Γ P F l z u u (reflexivity P u) d) d :=
  transportRefl (hl.identity (hz.substitute hP.weaken)) hu (hd.convert (replaceAt hP hF hl hz hu).symmetric)
end Replace

section Endpoint
variable (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q)
def baseEndpoint : Equal (Ω := Ω) (comp (base Γ A x) (endpoint Γ A x y q)) (identitySub Γ) :=
  (hx.family.weaken.assoc hx.pathProjection (hx.endpoint hy hq)).transitive
    ((Equal.comp (.reflexive _) (hx.endpointProjection hy hq)).transitive hy.sectionWeaken)
def baseTypeEndpoint (hC : Ty (Ω := Ω) Γ C) : Equal (Ω := Ω) (subTy (subTy C (base Γ A x)) (endpoint Γ A x y q)) C :=
  (hC.subComp (baseTyped hx) (hx.endpoint hy hq)).transitive
    ((Equal.subTy (.reflexive _) (baseEndpoint hx hy hq)).transitive hC.subId)
def baseTermEndpoint (ht : Tm (Ω := Ω) Γ C t) : Equal (Ω := Ω) (subTm (subTm t (base Γ A x)) (endpoint Γ A x y q)) t :=
  (ht.subComp (baseTyped hx) (hx.endpoint hy hq)).transitive
    ((Equal.subTm (.reflexive _) (baseEndpoint hx hy hq)).transitive ht.subId)
def imageEndpoint : Equal (Ω := Ω) (subTm (image Γ A x e) (endpoint Γ A x y q)) (ordinaryApply Γ A y e) :=
  (he.subComp hx.pathProjection (hx.endpoint hy hq)).transitive (Equal.subTm (.reflexive _) (hx.endpointProjection hy hq))

end Endpoint
abbrev fiberAtEndpoint (Γ A B x y q e : Expression V) := subTy (fiber Γ A B x e) (endpoint Γ A x y q)
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
