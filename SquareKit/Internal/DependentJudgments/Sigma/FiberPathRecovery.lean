import SquareKit.Internal.DependentJudgments.Sigma.FiberPathNormalization
import SquareKit.Internal.DependentJudgments.Sigma.FiberPathEncoding

/-! Decoding followed by encoding recovers the whole path-fiber pair. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A σ τ : Expression V}
local notation "SEqual" => Reindexing.Equal (Ω := Ω)
private def recipe {T : Theory Sigma.signature} {W : Type} (t : Expression W) (a b : W → Expression V)
    (h : ∀ w, Derivation T Ω (.eq (a w) (b w))) : Derivation T Ω (.eq (t.subst a) (t.subst b)) := by
  induction t with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih

private def liftCongr (h : Equal (Ω := Ω) σ τ) : Equal (Ω := Ω) (lift Δ A σ) (lift Δ A τ) := by
  have hh := recipe (lift (.var 0) (.var 1) (.var 2) : Expression (Fin 3)) ![Δ,A,σ] ![Δ,A,τ]
    (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases h (fun i => nomatch i))))
  convert hh using 1
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

private def sIdentity {A A' x x' y y' : Expression V} (ha : SEqual A A') (hx : SEqual x x') (hy : SEqual y y') :
    SEqual (identity A x y) (identity A' x' y') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inr .identity)) (Fin.cases ha (Fin.cases hx (Fin.cases hy (fun i => nomatch i))))
private def stableCut {n : Nat} (prem : Fin n → Judgment V) {out : Judgment V}
    (proof : Derivation Sigma.theory (List.ofFn prem) out)
    (h : ∀ i, Derivation Reindexing.theory Ω (prem i)) : Derivation Reindexing.theory Ω out :=
  (Reindexing.retain proof).cut (by
    classical
    intro p hp
    let i := Classical.choose (List.mem_ofFn.mp hp)
    have hi : prem i = p := Classical.choose_spec (List.mem_ofFn.mp hp)
    exact hi ▸ h i)

end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B e x y q : Expression V}
variable (hx : Tm (Ω := Ω) Γ A x) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)

abbrev pathType (Γ A x : Expression V) := identity (ar Γ A x) (fixed Γ A x) (moving Γ A x)
abbrev genericPath (Γ A x : Expression V) := generic (extend Γ A) (pathFamily Γ A x)
def genericPathTyped : Tm (Ω := Ω) (path A x) (pathType Γ A x) (genericPath Γ A x) :=
  (hx.pathFamily.generic.recontext hx.pathDef.symmetric).convert
    (((hx.substitute hx.family.weaken).identitySub hx.family.generic hx.pathProjection).transitive
      (Equal.identity (hx.family.subComp hx.family.weaken hx.pathProjection) (hx.subComp hx.family.weaken hx.pathProjection) (.reflexive _)))
def genericPathEndpoint (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q) :
    Equal (Ω := Ω) (subTm (genericPath Γ A x) (endpoint Γ A x y q)) q :=
  hx.pathFamily.variablePair hy.section (hq.convert (hx.pathFamilySection hy).symmetric)
def genericPathRoot : Equal (Ω := Ω) (subTm (genericPath Γ A x) (root A x)) (reflexivity A x) :=
  (Equal.subTm (.reflexive _) hx.rootDef).transitive (genericPathEndpoint hx hx hx.reflexivity)

def pathTypeRoot : Equal (Ω := Ω) (subTy (pathType Γ A x) (root A x)) (identity A x x) :=
  ((fixedTyped hx).identitySub (movingTyped hx) hx.root).transitive
    (Equal.identity (baseTypeRoot hx hx.family) (baseTermRoot hx hx) (movingRoot hx))
def pathTypeEndpoint (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q) :
    Equal (Ω := Ω) (subTy (pathType Γ A x) (endpoint Γ A x y q)) (identity A x y) :=
  ((fixedTyped hx).identitySub (movingTyped hx) (hx.endpoint hy hq)).transitive
    (Equal.identity (baseTypeEndpoint hx hy hq hx.family) (baseTermEndpoint hx hy hq hx) (movingEndpoint hx hy hq))

abbrev diagonalFirstBody (Γ A B x e : Expression V) := firstBody (path A x) (ar Γ A x) (body Γ A B x e)
abbrev diagonalProjected (Γ A B x e : Expression V) :=
  ordinaryAp (path A x) (fiber Γ A B x e) (ar Γ A x) (left Γ A B x e) (right Γ A B x e)
    (diagonal Γ A B x e) (diagonalFirstBody Γ A B x e)
def diagonalFirstBodyTyped : Tm (Ω := Ω) (extend (path A x) (fiber Γ A B x e))
    (subTy (ar Γ A x) (weaken (path A x) (fiber Γ A B x e))) (diagonalFirstBody Γ A B x e) :=
  firstBodyTyped (arTyped hx) (bodyTyped hx hB he)
def diagonalFirstLeft : Equal (Ω := Ω)
    (ordinaryApply (path A x) (fiber Γ A B x e) (left Γ A B x e) (diagonalFirstBody Γ A B x e)) (fixed Γ A x) :=
  (firstBodyAt (arTyped hx) (bodyTyped hx hB he) (leftTyped hx hB he)).transitive
    (sigmaFirstPair (arTyped hx) (bodyTyped hx hB he) (fixedTyped hx) (leftProofTyped hx hB he))
def diagonalFirstRight : Equal (Ω := Ω)
    (ordinaryApply (path A x) (fiber Γ A B x e) (right Γ A B x e) (diagonalFirstBody Γ A B x e)) (moving Γ A x) :=
  (firstBodyAt (arTyped hx) (bodyTyped hx hB he) (rightTyped hx hB he)).transitive
    (sigmaFirstPair (arTyped hx) (bodyTyped hx hB he) (movingTyped hx) (rightProofTyped hx hB he))
def diagonalProjectedTyped : Tm (Ω := Ω) (path A x) (pathType Γ A x) (diagonalProjected Γ A B x e) :=
  (Tm.ordinaryAp (arTyped hx) (diagonalFirstBodyTyped hx hB he) (leftTyped hx hB he) (rightTyped hx hB he) (diagonalTyped hx hB he)).convert
    (Equal.identity (.reflexive _) (diagonalFirstLeft hx hB he) (diagonalFirstRight hx hB he))

/-- Root computation uses the pulled projection directly and needs no Sigma stability. -/
def diagonalProjectedRoot : Equal (Ω := Ω) (subTm (diagonalProjected Γ A B x e) (root A x)) (reflexivity A x) := by
  have hF := (arTyped hx).sigma (bodyTyped hx hB he)
  have hf := diagonalFirstBodyTyped hx hB he
  have hr := rightTyped hx hB he
  have hrs := hr.substitute hx.root
  have hfs := FiberNormalization.pulledMapType hF (arTyped hx) hf hx.root
  have ha := (applyPulled hF hf hx.root hrs).transitive
    ((applySub hF hf hr hx.root).symmetric.transitive
      ((Equal.subTm (diagonalFirstRight hx hB he) (.reflexive _)).transitive (movingRoot hx)))
  exact (PathMapComparison.ordinaryApSub (arTyped hx) hf (leftTyped hx hB he) hx.root hr (diagonalTyped hx hB he)).transitive
    ((PathMapComparison.apCongr (.reflexive _) (.reflexive _) (.reflexive _) (leftRightRoot hx hB he)
      (.reflexive _) (diagonalBeta hx hB he) (.reflexive _)).transitive
      ((PathMapComparison.ordinaryApRefl ((arTyped hx).substitute hx.root) hfs hrs).transitive
        (eqRefl (baseTypeRoot hx hx.family) ha)))

abbrev diagonalRecoveryMotive (Γ A B x e : Expression V) :=
  identity (pathType Γ A x) (diagonalProjected Γ A B x e) (genericPath Γ A x)
abbrev diagonalRecoveryBranch (A x : Expression V) := reflexivity (identity A x x) (reflexivity A x)
abbrev diagonalRecovery (Γ A B x e : Expression V) :=
  basedJ A x (diagonalRecoveryMotive Γ A B x e) (diagonalRecoveryBranch A x)
def diagonalRecoveryMotiveTyped : Ty (Ω := Ω) (path A x) (diagonalRecoveryMotive Γ A B x e) :=
  (diagonalProjectedTyped hx hB he).identity (genericPathTyped hx)
def diagonalRecoveryMotiveRoot : Equal (Ω := Ω)
    (subTy (diagonalRecoveryMotive Γ A B x e) (root A x))
    (identity (identity A x x) (reflexivity A x) (reflexivity A x)) :=
  ((diagonalProjectedTyped hx hB he).identitySub (genericPathTyped hx) hx.root).transitive
    (Equal.identity (pathTypeRoot hx) (diagonalProjectedRoot hx hB he) (genericPathRoot hx))
def diagonalRecoveryBranchTyped : Tm (Ω := Ω) Γ (subTy (diagonalRecoveryMotive Γ A B x e) (root A x)) (diagonalRecoveryBranch A x) :=
  hx.reflexivity.reflexivity.convert (diagonalRecoveryMotiveRoot hx hB he).symmetric
def diagonalRecoveryTyped : Tm (Ω := Ω) (path A x) (diagonalRecoveryMotive Γ A B x e) (diagonalRecovery Γ A B x e) :=
  hx.basedJ (diagonalRecoveryMotiveTyped hx hB he) (diagonalRecoveryBranchTyped hx hB he)
def diagonalRecoveryBeta : Equal (Ω := Ω)
    (subTm (diagonalRecovery Γ A B x e) (root A x)) (diagonalRecoveryBranch A x) :=
  hx.basedJBeta (diagonalRecoveryMotiveTyped hx hB he) (diagonalRecoveryBranchTyped hx hB he)

/-- General q recovery for the reindexed diagonal projection, before canonical conversion. -/
def diagonalRecoveryAt (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q) :
    Tm (Ω := Ω) Γ
      (identity (identity A x y) (subTm (diagonalProjected Γ A B x e) (endpoint Γ A x y q)) q)
      (subTm (diagonalRecovery Γ A B x e) (endpoint Γ A x y q)) :=
  ((diagonalRecoveryTyped hx hB he).substitute (hx.endpoint hy hq)).convert
    (((diagonalProjectedTyped hx hB he).identitySub (genericPathTyped hx) (hx.endpoint hy hq)).transitive
      (Equal.identity (pathTypeEndpoint hx hy hq) (.reflexive _) (genericPathEndpoint hx hy hq)))
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding

namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A B F e x y q σ : Expression V}
local notation "SEqual" => Reindexing.Equal (Ω := Ω)
private def sFirstBody {A A' F F' : Expression V} (hA : SEqual A A') (hF : SEqual F F') :
    SEqual (firstBody Γ A F) (firstBody Γ A' F') := by
  have hh := recipe (firstBody (.var 0) (.var 1) (.var 2) : Expression (Fin 3))
    ![Γ,A,F] ![Γ,A',F'] (Fin.cases (.reflexive _) (Fin.cases hA (Fin.cases hF (fun i => nomatch i))))
  convert hh using 1
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

private def sApCongr {g g' a a' c c' x x' y y' p p' t t' : Expression V}
    (hg : SEqual g g') (ha : SEqual a a') (hc : SEqual c c')
    (hx : SEqual x x') (hy : SEqual y y') (hp : SEqual p p') (ht : SEqual t t') :
    SEqual (ordinaryAp g a c x y p t) (ordinaryAp g' a' c' x' y' p' t') := by
  let prem : Fin 7 → Judgment V := ![.eq g g', .eq a a', .eq c c', .eq x x', .eq y y', .eq p p', .eq t t']
  have hh (i : Fin 7) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (PathMapComparison.apCongr (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (hh 6))
    (Fin.cases hg (Fin.cases ha (Fin.cases hc (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases ht (fun i => nomatch i))))))))

variable (hx : Tm (Ω := Ω) Γ A x) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q)
def diagonalFirstBodyEndpoint : SEqual
    (subTm (diagonalFirstBody Γ A B x e) (lift Γ (fiber Γ A B x e) (endpoint Γ A x y q)))
    (firstBody Γ A (canonicalBody Γ A B e y)) :=
  (firstBodySub (arTyped hx) (bodyTyped hx hB he) (hx.endpoint hy hq)).transitive
    (sFirstBody (Reindexing.retain (baseTypeEndpoint hx hy hq hx.family)) (Reindexing.retain (bodyEndpoint hx hB he hy hq)))

def diagonalProjectedEndpoint : SEqual
    (subTm (diagonalProjected Γ A B x e) (endpoint Γ A x y q))
    (firstProjected Γ A B e x y q (ordinaryAp Γ A B x y q e)
      (reflexivity (canonicalP Γ A B e x y) (ordinaryAp Γ A B x y q e))) :=
  (Reindexing.retain (PathMapComparison.ordinaryApSub (arTyped hx) (diagonalFirstBodyTyped hx hB he)
    (leftTyped hx hB he) (hx.endpoint hy hq) (rightTyped hx hB he) (diagonalTyped hx hB he))).transitive
    (sApCongr (.reflexive _) (canonicalFiberEq hx hB he hy hq) (Reindexing.retain (baseTypeEndpoint hx hy hq hx.family))
      (canonicalDiagonalLeftEq hx hB he hy hq) (canonicalRightEq hx hB he hy hq) (canonicalDecodeRefl hx hB he hy hq).symmetric
      (diagonalFirstBodyEndpoint hx hB he hy hq))

/-- Arbitrary q recovered at r=refl, with the canonical projection and chosen D. -/
def canonicalDiagonalRecovery : Reindexing.Tm (Ω := Ω) Γ
    (firstRecoveryType Γ A B e x y q (ordinaryAp Γ A B x y q e)
      (reflexivity (canonicalP Γ A B e x y) (ordinaryAp Γ A B x y q e)))
    (subTm (diagonalRecovery Γ A B x e) (endpoint Γ A x y q)) :=
  Reindexing.Tm.convert (Reindexing.retain (diagonalRecoveryAt hx hB he hy hq))
    (sIdentity (.reflexive _) (diagonalProjectedEndpoint hx hB he hy hq) (.reflexive _))
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding

namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.ConstantProjection
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ P F A x z f l u p r d q k : Expression V}
variable (hP : Ty (Ω := Ω) Γ P) (hF : Ty (Ω := Ω) Γ F) (hA : Ty (Ω := Ω) Γ A)
    (hx : Tm (Ω := Ω) Γ A x) (hz : Tm (Ω := Ω) Γ F z)
    (hf : Tm (Ω := Ω) (extend Γ F) (subTy A (weaken Γ F)) f)
    (hl : Tm (Ω := Ω) (extend Γ P) (subTy F (weaken Γ P)) l)
    (hu : Tm (Ω := Ω) Γ P u)
    (hc : Equal (Ω := Ω) (subTm f (pairSub F (weaken Γ P) l)) (subTm x (weaken Γ P)))
    (hd : Tm (Ω := Ω) Γ (identity F (ordinaryApply Γ P u l) z) d)
    (hq : Tm (Ω := Ω) Γ (identity A x (ordinaryApply Γ F z f)) q)
    (hk : Tm (Ω := Ω) Γ
      (identity (identity A x (ordinaryApply Γ F z f)) (ordinaryAp Γ F A (ordinaryApply Γ P u l) z d f) q) k)

abbrev carrier (Γ P F u : Expression V) := subTy F (base Γ P u)
abbrev codomain (Γ P A u : Expression V) := subTy A (base Γ P u)
abbrev leftPoint (Γ P l u : Expression V) := subTm l (pathProjection Γ P u)
abbrev rightPoint (Γ P z u : Expression V) := subTm z (base Γ P u)
abbrev function (Γ P F f u : Expression V) := subTm f (lift (path P u) F (base Γ P u))
abbrev transported (Γ P F l z u d : Expression V) := transportGeneric Γ P (replaceFamily Γ P F l z) u d
abbrev projected (Γ P F A l z f u d : Expression V) :=
  ordinaryAp (path P u) (carrier Γ P F u) (codomain Γ P A u) (leftPoint Γ P l u) (rightPoint Γ P z u)
    (transported Γ P F l z u d) (function Γ P F f u)
abbrev resultType (Γ P F A x z f u : Expression V) :=
  identity (codomain Γ P A u) (subTm x (base Γ P u)) (subTm (ordinaryApply Γ F z f) (base Γ P u))
abbrev motive (Γ P F A x z f l u d q : Expression V) :=
  identity (resultType Γ P F A x z f u) (projected Γ P F A l z f u d) (subTm q (base Γ P u))
abbrev recovery (Γ P F A x z f l u d q k : Expression V) :=
  basedJ P u (motive Γ P F A x z f l u d q) k

def leftTyped : Tm (Ω := Ω) (path P u) (carrier Γ P F u) (leftPoint Γ P l u) :=
  (hl.substitute hu.pathProjection).convert (hF.subComp hP.weaken hu.pathProjection)
def rightTyped : Tm (Ω := Ω) (path P u) (carrier Γ P F u) (rightPoint Γ P z u) := hz.substitute (baseTyped hu)
def functionTyped : Tm (Ω := Ω) (extend (path P u) (carrier Γ P F u))
    (subTy (codomain Γ P A u) (weaken (path P u) (carrier Γ P F u))) (function Γ P F f u) :=
  FiberNormalization.pulledMapType hF hA hf (baseTyped hu)

def leftApply : Equal (Ω := Ω)
    (ordinaryApply (path P u) (carrier Γ P F u) (leftPoint Γ P l u) (function Γ P F f u)) (subTm x (base Γ P u)) :=
  (applyPulled hF hf (baseTyped hu) (leftTyped hP hF hl hu)).transitive
    ((Equal.subTm (.reflexive _) (hF.pairComp hP.weaken hl hu.pathProjection).symmetric).transitive
      ((hf.subComp (Sub.pair hF hP.weaken hl) hu.pathProjection).symmetric.transitive
        ((Equal.subTm hc (.reflexive _)).transitive (hx.subComp hP.weaken hu.pathProjection))))
def rightApply : Equal (Ω := Ω)
    (ordinaryApply (path P u) (carrier Γ P F u) (rightPoint Γ P z u) (function Γ P F f u))
    (subTm (ordinaryApply Γ F z f) (base Γ P u)) :=
  (applyPulled hF hf (baseTyped hu) (rightTyped hz hu)).transitive (applySub hF hf hz (baseTyped hu)).symmetric

def transportedTyped : Tm (Ω := Ω) (path P u)
    (identity (carrier Γ P F u) (leftPoint Γ P l u) (rightPoint Γ P z u)) (transported Γ P F l z u d) :=
  (Tm.transportGeneric (hl.identity (hz.substitute hP.weaken)) hu
    (hd.convert (replaceAt hP hF hl hz hu).symmetric)).convert
      ((hl.identitySub (hz.substitute hP.weaken) hu.pathProjection).transitive
        (Equal.identity (hF.subComp hP.weaken hu.pathProjection) (.reflexive _) (hz.subComp hP.weaken hu.pathProjection)))
def projectedTyped : Tm (Ω := Ω) (path P u) (resultType Γ P F A x z f u) (projected Γ P F A l z f u d) :=
  (Tm.ordinaryAp (hA.substitute (baseTyped hu)) (functionTyped hF hA hf hu)
    (leftTyped hP hF hl hu) (rightTyped hz hu) (transportedTyped hP hF hz hl hu hd)).convert
      (Equal.identity (.reflexive _) (leftApply hP hF hx hf hl hu hc) (rightApply hF hz hf hu))
def qTyped : Tm (Ω := Ω) (path P u) (resultType Γ P F A x z f u) (subTm q (base Γ P u)) :=
  (hq.substitute (baseTyped hu)).convert (hx.identitySub (applyTyped hA hf hz) (baseTyped hu))
def motiveTyped : Ty (Ω := Ω) (path P u) (motive Γ P F A x z f l u d q) :=
  (projectedTyped hP hF hA hx hz hf hl hu hc hd).identity (qTyped hA hx hz hf hu hq)

def functionRoot : Equal (Ω := Ω)
    (subTm (function Γ P F f u) (lift Γ (carrier Γ P F u) (root P u))) f :=
  (hf.subComp (InjectiveFiber.liftSub hF (baseTyped hu)) (InjectiveFiber.liftSub (hF.substitute (baseTyped hu)) hu.root)).transitive
    ((Equal.subTm (.reflexive _) ((PathMapComparison.liftComp (baseTyped hu) hu.root hF).transitive
      ((liftCongr (baseRoot hu)).transitive (PathMapComparison.liftId hF)))).transitive hf.subId)
def leftRoot : Equal (Ω := Ω) (subTm (leftPoint Γ P l u) (root P u)) (ordinaryApply Γ P u l) :=
  (hl.subComp hu.pathProjection hu.root).transitive (Equal.subTm (.reflexive _) hu.rootProjection)
def transportedRoot : Equal (Ω := Ω) (subTm (transported Γ P F l z u d) (root P u)) d :=
  Tm.transportGenericRoot (hl.identity (hz.substitute hP.weaken)) hu (hd.convert (replaceAt hP hF hl hz hu).symmetric)
def projectedRoot : Equal (Ω := Ω) (subTm (projected Γ P F A l z f u d) (root P u))
    (ordinaryAp Γ F A (ordinaryApply Γ P u l) z d f) :=
  (PathMapComparison.ordinaryApSub (hA.substitute (baseTyped hu)) (functionTyped hF hA hf hu)
    (leftTyped hP hF hl hu) hu.root (rightTyped hz hu) (transportedTyped hP hF hz hl hu hd)).transitive
      (PathMapComparison.apCongr (.reflexive _) (baseTypeRoot hu hF) (baseTypeRoot hu hA)
        (leftRoot hl hu) (baseTermRoot hu hz) (transportedRoot hP hF hz hl hu hd) (functionRoot hF hf hu))
def resultTypeRoot : Equal (Ω := Ω) (subTy (resultType Γ P F A x z f u) (root P u))
    (identity A x (ordinaryApply Γ F z f)) :=
  ((hx.substitute (baseTyped hu)).identitySub ((applyTyped hA hf hz).substitute (baseTyped hu)) hu.root).transitive
    (Equal.identity (baseTypeRoot hu hA) (baseTermRoot hu hx) (baseTermRoot hu (applyTyped hA hf hz)))
def motiveRoot : Equal (Ω := Ω) (subTy (motive Γ P F A x z f l u d q) (root P u))
    (identity (identity A x (ordinaryApply Γ F z f)) (ordinaryAp Γ F A (ordinaryApply Γ P u l) z d f) q) :=
  ((projectedTyped hP hF hA hx hz hf hl hu hc hd).identitySub (qTyped hA hx hz hf hu hq) hu.root).transitive
    (Equal.identity (resultTypeRoot hA hx hz hf hu) (projectedRoot hP hF hA hz hf hl hu hd) (baseTermRoot hu hq))
def recoveryTyped : Tm (Ω := Ω) (path P u) (motive Γ P F A x z f l u d q) (recovery Γ P F A x z f l u d q k) :=
  hu.basedJ (motiveTyped hP hF hA hx hz hf hl hu hc hd hq)
    (hk.convert (motiveRoot hP hF hA hx hz hf hl hu hc hd hq).symmetric)

variable (hp : Tm (Ω := Ω) Γ P p) (hr : Tm (Ω := Ω) Γ (identity P u p) r)
def functionEndpoint : Equal (Ω := Ω)
    (subTm (function Γ P F f u) (lift Γ (carrier Γ P F u) (endpoint Γ P u p r))) f :=
  (hf.subComp (InjectiveFiber.liftSub hF (baseTyped hu)) (InjectiveFiber.liftSub (hF.substitute (baseTyped hu)) (hu.endpoint hp hr))).transitive
    ((Equal.subTm (.reflexive _) ((PathMapComparison.liftComp (baseTyped hu) (hu.endpoint hp hr) hF).transitive
      ((liftCongr (baseEndpoint hu hp hr)).transitive (PathMapComparison.liftId hF)))).transitive hf.subId)
def leftEndpoint : Equal (Ω := Ω) (subTm (leftPoint Γ P l u) (endpoint Γ P u p r)) (ordinaryApply Γ P p l) :=
  (hl.subComp hu.pathProjection (hu.endpoint hp hr)).transitive (Equal.subTm (.reflexive _) (hu.endpointProjection hp hr))
def projectedEndpoint : Equal (Ω := Ω) (subTm (projected Γ P F A l z f u d) (endpoint Γ P u p r))
    (ordinaryAp Γ F A (ordinaryApply Γ P p l) z (replace Γ P F l z u p r d) f) :=
  (PathMapComparison.ordinaryApSub (hA.substitute (baseTyped hu)) (functionTyped hF hA hf hu)
    (leftTyped hP hF hl hu) (hu.endpoint hp hr) (rightTyped hz hu) (transportedTyped hP hF hz hl hu hd)).transitive
      (PathMapComparison.apCongr (.reflexive _) (baseTypeEndpoint hu hp hr hF) (baseTypeEndpoint hu hp hr hA)
        (leftEndpoint hl hu hp hr) (baseTermEndpoint hu hp hr hz) (.reflexive _) (functionEndpoint hF hf hu hp hr))
def resultTypeEndpoint : Equal (Ω := Ω) (subTy (resultType Γ P F A x z f u) (endpoint Γ P u p r))
    (identity A x (ordinaryApply Γ F z f)) :=
  ((hx.substitute (baseTyped hu)).identitySub ((applyTyped hA hf hz).substitute (baseTyped hu)) (hu.endpoint hp hr)).transitive
    (Equal.identity (baseTypeEndpoint hu hp hr hA) (baseTermEndpoint hu hp hr hx) (baseTermEndpoint hu hp hr (applyTyped hA hf hz)))

/-- Recovery extends along every r when the varying left inclusion has constant projection. -/
def recoveryAt : Tm (Ω := Ω) Γ
    (identity (identity A x (ordinaryApply Γ F z f))
      (ordinaryAp Γ F A (ordinaryApply Γ P p l) z (replace Γ P F l z u p r d) f) q)
    (subTm (recovery Γ P F A x z f l u d q k) (endpoint Γ P u p r)) :=
  ((recoveryTyped hP hF hA hx hz hf hl hu hc hd hq hk).substitute (hu.endpoint hp hr)).convert
    (((projectedTyped hP hF hA hx hz hf hl hu hc hd).identitySub (qTyped hA hx hz hf hu hq) (hu.endpoint hp hr)).transitive
      (Equal.identity (resultTypeEndpoint hA hx hz hf hu hp hr) (projectedEndpoint hP hF hA hz hf hl hu hd hp hr)
        (baseTermEndpoint hu hp hr hq)))
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.ConstantProjection

namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B e x y q p r : Expression V}
local notation "SEqual" => Reindexing.Equal (Ω := Ω)

/-- The entire fixed-first-coordinate inclusion has constant first projection. -/
def insertFirstConstant {D : Expression V} (hA : Ty (Ω := Ω) Γ A)
    (hD : Ty (Ω := Ω) (extend Γ A) D) (hx : Tm (Ω := Ω) Γ A x) :
    Equal (Ω := Ω)
      (subTm (firstBody Γ A D) (pairSub (sigma A D) (weaken Γ (pointFiber Γ A D x)) (insert Γ A D x)))
      (subTm x (weaken Γ (pointFiber Γ A D x))) := by
  have hP := hD.substitute hx.section
  have hv := hP.generic.convert (hD.subComp hx.section hP.weaken)
  have hs := hx.section.comp hP.weaken
  have ht := Sub.pair hD hs hv
  have hpacked := (hA.pack hD).comp ht
  have over := ((hA.sigma hD).weaken.assoc (hA.pack hD) ht).symmetric.transitive
    ((Equal.comp (hA.packOver hD) (.reflexive _)).transitive
      ((hA.weaken.assoc hD.weaken ht).transitive
        ((Equal.comp (.reflexive _) (hD.weakenPair hs hv)).transitive
          ((hA.weaken.assoc hx.section hP.weaken).symmetric.transitive
            ((Equal.comp hx.sectionWeaken (.reflexive _)).transitive hP.weaken.idLeft)))))
  have insertionFactor : Equal (Ω := Ω)
      (pairSub (sigma A D) (weaken Γ (pointFiber Γ A D x)) (insert Γ A D x))
      (comp (Sigma.pack A D) (pairSub D (comp (sectionSub Γ A x) (weaken Γ (pointFiber Γ A D x))) (generic Γ (pointFiber Γ A D x)))) :=
    (Equal.pairSub (.reflexive _) over.symmetric (.reflexive _)).transitive ((hA.sigma hD).pairEta hpacked)
  have firstPack : Equal (Ω := Ω) (comp (firstSub Γ A D) (Sigma.pack A D)) (weaken (extend Γ A) D) :=
    (hD.weaken.assoc (hA.unpack hD) (hA.pack hD)).transitive
      ((Equal.comp (.reflexive _) (hA.beta hD)).transitive hD.weaken.idRight)
  have firstFactor : Equal (Ω := Ω)
      (comp (firstSub Γ A D) (pairSub (sigma A D) (weaken Γ (pointFiber Γ A D x)) (insert Γ A D x)))
      (comp (sectionSub Γ A x) (weaken Γ (pointFiber Γ A D x))) :=
    (Equal.comp (.reflexive _) insertionFactor).transitive
      (((firstSubTyped hA hD).assoc (hA.pack hD) ht).symmetric.transitive
        ((Equal.comp firstPack (.reflexive _)).transitive (hD.weakenPair hs hv)))
  exact (hA.generic.subComp (firstSubTyped hA hD) (Sub.pair (hA.sigma hD) hP.weaken (insertTyped hA hD hx))).transitive
    ((Equal.subTm (.reflexive _) firstFactor).transitive
      ((hA.generic.subComp hx.section hP.weaken).symmetric.transitive (Equal.subTm hx.sectionGeneric (.reflexive _))))

private def stableConstantRecovery {P F A x z f l u p r d q k : Expression V}
    (hP : Reindexing.Ty (Ω := Ω) Γ P) (hF : Reindexing.Ty (Ω := Ω) Γ F) (hA : Reindexing.Ty (Ω := Ω) Γ A)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hz : Reindexing.Tm (Ω := Ω) Γ F z)
    (hf : Reindexing.Tm (Ω := Ω) (extend Γ F) (subTy A (weaken Γ F)) f)
    (hl : Reindexing.Tm (Ω := Ω) (extend Γ P) (subTy F (weaken Γ P)) l)
    (hu : Reindexing.Tm (Ω := Ω) Γ P u)
    (hc : SEqual (subTm f (pairSub F (weaken Γ P) l)) (subTm x (weaken Γ P)))
    (hd : Reindexing.Tm (Ω := Ω) Γ (identity F (ordinaryApply Γ P u l) z) d)
    (hq : Reindexing.Tm (Ω := Ω) Γ (identity A x (ordinaryApply Γ F z f)) q)
    (hk : Reindexing.Tm (Ω := Ω) Γ
      (identity (identity A x (ordinaryApply Γ F z f)) (ordinaryAp Γ F A (ordinaryApply Γ P u l) z d f) q) k)
    (hp : Reindexing.Tm (Ω := Ω) Γ P p) (hr : Reindexing.Tm (Ω := Ω) Γ (identity P u p) r) :
    Reindexing.Tm (Ω := Ω) Γ
      (identity (identity A x (ordinaryApply Γ F z f))
        (ordinaryAp Γ F A (ordinaryApply Γ P p l) z (replace Γ P F l z u p r d) f) q)
      (subTm (ConstantProjection.recovery Γ P F A x z f l u d q k) (endpoint Γ P u p r)) := by
  let prem : Fin 14 → Judgment V := ![family Γ P, family Γ F, family Γ A, term Γ A x, term Γ F z,
    term (extend Γ F) (subTy A (weaken Γ F)) f, term (extend Γ P) (subTy F (weaken Γ P)) l, term Γ P u,
    .eq (subTm f (pairSub F (weaken Γ P) l)) (subTm x (weaken Γ P)),
    term Γ (identity F (ordinaryApply Γ P u l) z) d,
    term Γ (identity A x (ordinaryApply Γ F z f)) q,
    term Γ (identity (identity A x (ordinaryApply Γ F z f)) (ordinaryAp Γ F A (ordinaryApply Γ P u l) z d f) q) k,
    term Γ P p, term Γ (identity P u p) r]
  have hh (i : Fin 14) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (ConstantProjection.recoveryAt (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (hh 6) (hh 7) (hh 8) (hh 9) (hh 10) (hh 11) (hh 12) (hh 13))
    (Fin.cases hP (Fin.cases hF (Fin.cases hA (Fin.cases hx (Fin.cases hz (Fin.cases hf (Fin.cases hl (Fin.cases hu
      (Fin.cases hc (Fin.cases hd (Fin.cases hq (Fin.cases hk (Fin.cases hp (Fin.cases hr (fun i => nomatch i)))))))))))))))

variable (hx : Tm (Ω := Ω) Γ A x) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q)

abbrev canonicalRecovery (Γ A B e x y q p r : Expression V) :=
  subTm (ConstantProjection.recovery Γ (canonicalP Γ A B e x y) (canonicalFiber Γ A B e y) A x
    (canonicalRight Γ A B e y) (firstBody Γ A (canonicalBody Γ A B e y)) (canonicalInsert Γ A B e x y)
    (ordinaryAp Γ A B x y q e) (subTm (diagonal Γ A B x e) (endpoint Γ A x y q)) q
    (subTm (diagonalRecovery Γ A B x e) (endpoint Γ A x y q)))
    (endpoint Γ (canonicalP Γ A B e x y) (ordinaryAp Γ A B x y q e) p r)

/-- Full first-projection recovery for arbitrary q,p,r; no sethood premise. -/
def canonicalRecoveryTyped
    (hp : Tm (Ω := Ω) Γ (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) p)
    (hr : Tm (Ω := Ω) Γ (identity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) (ordinaryAp Γ A B x y q e) p) r) :
    Reindexing.Tm (Ω := Ω) Γ (firstRecoveryType Γ A B e x y q p r) (canonicalRecovery Γ A B e x y q p r) := by
  have hD := canonicalBodyTyped hx hB he hy
  have hP := hD.substitute hx.section
  have hF := hx.family.sigma hD
  have hf := firstBodyTyped hx.family hD
  have hl := insertTyped hx.family hD hx
  have hu := canonicalUTyped hx hB he hy hq
  have hp' := hp.convert (canonicalPEq hx hB he hy).symmetric
  have hr' := hr.convert (Equal.identity (canonicalPEq hx hB he hy).symmetric (.reflexive _) (.reflexive _))
  have hq' := hq.convert (Equal.identity (.reflexive _) (.reflexive _) (canonicalFirstRight hx hB he hy).symmetric)
  have hk := Reindexing.Tm.convert (canonicalDiagonalRecovery hx hB he hy hq)
    (sIdentity (sIdentity (.reflexive _) (.reflexive _) (Reindexing.retain (canonicalFirstRight hx hB he hy)).symmetric)
      (sApCongr (.reflexive _) (.reflexive _) (.reflexive _) (Reindexing.retain (insertAt hx.family hD hx hu)).symmetric
        (.reflexive _) (canonicalDecodeRefl hx hB he hy hq) (.reflexive _)) (.reflexive _))
  have out := stableConstantRecovery (Reindexing.retain hP) (Reindexing.retain hF) (Reindexing.retain hx.family)
    (Reindexing.retain hx) (Reindexing.retain (canonicalRightTyped hx hB he hy)) (Reindexing.retain hf) (Reindexing.retain hl)
    (Reindexing.retain hu) (Reindexing.retain (insertFirstConstant hx.family hD hx))
    (canonicalDiagonalInsert hx hB he hy hq) (Reindexing.retain hq') hk (Reindexing.retain hp') (Reindexing.retain hr')
  exact Reindexing.Tm.convert out
    (sIdentity (sIdentity (.reflexive _) (.reflexive _) (Reindexing.retain (canonicalFirstRight hx hB he hy)))
      (sApCongr (.reflexive _) (.reflexive _) (.reflexive _) (Reindexing.retain (insertAt hx.family hD hx hp')) (.reflexive _) (.reflexive _) (.reflexive _))
      (.reflexive _))
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding

namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B e x y q p r : Expression V}
variable (hx : Tm (Ω := Ω) Γ A x) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q)

/-- Recovery for fibers of the actual production action at the explicit insertion. -/
def canonicalProductionRecoveryTyped
    (hp : Tm (Ω := Ω) Γ (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) p)
    (hr : Tm (Ω := Ω) Γ (identity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e))
      (subTm (PathMap.action Γ A B e) (PathMapComparison.point Γ A x y q)) p) r) :
    Reindexing.Tm (Ω := Ω) Γ (firstRecoveryType Γ A B e x y q p r) (canonicalRecovery Γ A B e x y q p r) :=
  canonicalRecoveryTyped hx hB he hy hq hp
    (hr.convert (Equal.identity (.reflexive _) (PathMapComparison.productionAt hx.family hB he hx hy hq) (.reflexive _)))

/-- Finite premise package for retaining the checked construction in a larger source theory. -/
abbrev decoderRule : Rule Sigma.signature where
  parameterCount := 9
  hypotheses := 7
  premise := ![
    term (.var 0) (.var 1) (.var 4), family (.var 0) (.var 2),
    term (extend (.var 0) (.var 1)) (subTy (.var 2) (weaken (.var 0) (.var 1))) (.var 3),
    term (.var 0) (.var 1) (.var 5), term (.var 0) (identity (.var 1) (.var 4) (.var 5)) (.var 6),
    term (.var 0) (identity (.var 2) (ordinaryApply (.var 0) (.var 1) (.var 4) (.var 3)) (ordinaryApply (.var 0) (.var 1) (.var 5) (.var 3))) (.var 7),
    term (.var 0)
      (identity (identity (.var 2) (ordinaryApply (.var 0) (.var 1) (.var 4) (.var 3)) (ordinaryApply (.var 0) (.var 1) (.var 5) (.var 3)))
        (ordinaryAp (.var 0) (.var 1) (.var 2) (.var 4) (.var 5) (.var 6) (.var 3)) (.var 7)) (.var 8)]
  conclusion := term (.var 0)
    (identity (canonicalFiber (.var 0) (.var 1) (.var 2) (.var 3) (.var 5))
      (canonicalLeft (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 7))
      (canonicalRight (.var 0) (.var 1) (.var 2) (.var 3) (.var 5)))
    (canonicalDecode (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))
abbrev recoveryRule : Rule Sigma.signature := { decoderRule with
  conclusion := term (.var 0)
    (firstRecoveryType (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))
    (canonicalRecovery (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)) }

def decoderDerivation : Derivation Reindexing.theory (List.ofFn decoderRule.premise) decoderRule.conclusion := by
  have hh (i : Fin 7) : Derivation Sigma.theory (List.ofFn decoderRule.premise) (decoderRule.premise i) :=
    .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact canonicalDecodeTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (hh 6)
def recoveryDerivation : Derivation Reindexing.theory (List.ofFn recoveryRule.premise) recoveryRule.conclusion := by
  have hh (i : Fin 7) : Derivation Sigma.theory (List.ofFn recoveryRule.premise) (recoveryRule.premise i) :=
    .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact canonicalRecoveryTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (hh 6)
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding

namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.WholePair
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B e x y q p r s v : Expression V}
local notation "SEqual" => Reindexing.Equal (Ω := Ω)

private def stableEncode
    (hB : Reindexing.Ty (Ω := Ω) Γ B)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hs : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) s) :
    Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) (FiberPathEncoding.encode Γ A B e x y p s) := by
  let prem : Fin 6 → Judgment V := ![family Γ B, term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A x,term Γ A y, term Γ (FiberPathEncoding.imagePath Γ A B e x y) p, term Γ (FiberPathEncoding.source Γ A B e x y p) s]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (FiberPathEncoding.encodeTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hs (fun i => nomatch i)))))))
private def stableEncodeFirst
    (hB : Reindexing.Ty (Ω := Ω) Γ B)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hs : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) s) :
    SEqual (sigmaFirst Γ (FiberPathEncoding.domainPath A x y) (FiberPathEncoding.targetBody Γ A B e x y p) (FiberPathEncoding.encode Γ A B e x y p s))
      (FiberPathEncoding.firstAction Γ A B e x y p s) := by
  let prem : Fin 6 → Judgment V := ![family Γ B, term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A x,term Γ A y, term Γ (FiberPathEncoding.imagePath Γ A B e x y) p, term Γ (FiberPathEncoding.source Γ A B e x y p) s]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (FiberPathEncoding.encodeFirst (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hs (fun i => nomatch i)))))))
private def stablePropFiberPath {Q T z w k d : Expression V}
    (hQ : Reindexing.Ty (Ω := Ω) Γ Q) (hT : Reindexing.Ty (Ω := Ω) (extend Γ Q) T)
    (hz : Reindexing.Tm (Ω := Ω) Γ (sigma Q T) z) (hw : Reindexing.Tm (Ω := Ω) Γ (sigma Q T) w)
    (hk : Reindexing.Tm (Ω := Ω) Γ (identity Q (sigmaFirst Γ Q T z) (sigmaFirst Γ Q T w)) k)
    (hd : Reindexing.Tm (Ω := Ω) (pairwiseContext (extend Γ Q) T) (pairwiseBody (extend Γ Q) T) d) :
    Reindexing.Tm (Ω := Ω) Γ (identity (sigma Q T) z w) (propFiberPath Γ Q T z w k d) := by
  let prem : Fin 6 → Judgment V := ![family Γ Q, family (extend Γ Q) T, term Γ (sigma Q T) z, term Γ (sigma Q T) w,
    term Γ (identity Q (sigmaFirst Γ Q T z) (sigmaFirst Γ Q T w)) k,
    term (pairwiseContext (extend Γ Q) T) (pairwiseBody (extend Γ Q) T) d]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (Tm.propFiberPath (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hQ (Fin.cases hT (Fin.cases hz (Fin.cases hw (Fin.cases hk (Fin.cases hd (fun i => nomatch i)))))))

abbrev inputPair (Γ A B e x y p q r : Expression V) :=
  Sigma.pair Γ (FiberPathEncoding.domainPath A x y) (FiberPathEncoding.targetBody Γ A B e x y p) q r
abbrev composite (Γ A B e x y p q r : Expression V) :=
  FiberPathEncoding.encode Γ A B e x y p (canonicalDecode Γ A B e x y q p r)
abbrev pairRecovery (Γ A B e x y p q r v : Expression V) :=
  propFiberPath Γ (FiberPathEncoding.domainPath A x y) (FiberPathEncoding.targetBody Γ A B e x y p)
    (composite Γ A B e x y p q r) (inputPair Γ A B e x y p q r) (canonicalRecovery Γ A B e x y q p r) v

variable (hx : Tm (Ω := Ω) Γ A x) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hr : Tm (Ω := Ω) Γ (identity (FiberPathEncoding.imagePath Γ A B e x y) (ordinaryAp Γ A B x y q e) p) r)

def inputPairTyped : Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) (inputPair Γ A B e x y p q r) :=
  Tm.pair (hx.identity hy) (FiberPathEncoding.targetBodyTyped hB he hx hy hp) hq
    (hr.convert (FiberPathEncoding.targetBodyAt hB he hx hy hp hq).symmetric)
def compositeTyped : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) (composite Γ A B e x y p q r) :=
  stableEncode (Reindexing.retain hB) (Reindexing.retain he) (Reindexing.retain hx) (Reindexing.retain hy)
    (Reindexing.retain hp) (canonicalDecodeTyped hx hB he hy hq hp hr)
def compositeFirst : SEqual
    (sigmaFirst Γ (FiberPathEncoding.domainPath A x y) (FiberPathEncoding.targetBody Γ A B e x y p) (composite Γ A B e x y p q r))
    (firstProjected Γ A B e x y q p r) :=
  stableEncodeFirst (Reindexing.retain hB) (Reindexing.retain he) (Reindexing.retain hx) (Reindexing.retain hy)
    (Reindexing.retain hp) (canonicalDecodeTyped hx hB he hy hq hp hr)
def inputPairFirst : Equal (Ω := Ω)
    (sigmaFirst Γ (FiberPathEncoding.domainPath A x y) (FiberPathEncoding.targetBody Γ A B e x y p) (inputPair Γ A B e x y p q r)) q :=
  sigmaFirstPair (hx.identity hy) (FiberPathEncoding.targetBodyTyped hB he hx hy hp) hq
    (hr.convert (FiberPathEncoding.targetBodyAt hB he hx hy hp hq).symmetric)

/-- E(D(q,r))=(q,r), given an actual uniform proposition witness for K's second family. -/
def pairRecoveryTyped
    (hv : Reindexing.Tm (Ω := Ω)
      (pairwiseContext (extend Γ (FiberPathEncoding.domainPath A x y)) (FiberPathEncoding.targetBody Γ A B e x y p))
      (pairwiseBody (extend Γ (FiberPathEncoding.domainPath A x y)) (FiberPathEncoding.targetBody Γ A B e x y p)) v) :
    Reindexing.Tm (Ω := Ω) Γ
      (identity (FiberPathEncoding.target Γ A B e x y p) (composite Γ A B e x y p q r) (inputPair Γ A B e x y p q r))
      (pairRecovery Γ A B e x y p q r v) :=
  stablePropFiberPath (Reindexing.retain (hx.identity hy)) (Reindexing.retain (FiberPathEncoding.targetBodyTyped hB he hx hy hp))
    (compositeTyped hx hB he hy hq hp hr) (Reindexing.retain (inputPairTyped hx hB he hy hq hp hr))
    (Reindexing.Tm.convert (canonicalRecoveryTyped hx hB he hy hq hp hr)
      (sIdentity (.reflexive _) (compositeFirst hx hB he hy hq hp hr).symmetric (Reindexing.retain (inputPairFirst hx hB he hy hq hp hr)).symmetric)) hv

/-- The same whole-pair recovery accepts the exact selected production-action constraint. -/
def productionPairRecoveryTyped
    (hr : Tm (Ω := Ω) Γ (identity (FiberPathEncoding.imagePath Γ A B e x y)
      (subTm (PathMap.action Γ A B e) (PathMapComparison.point Γ A x y q)) p) r)
    (hv : Reindexing.Tm (Ω := Ω)
      (pairwiseContext (extend Γ (FiberPathEncoding.domainPath A x y)) (FiberPathEncoding.targetBody Γ A B e x y p))
      (pairwiseBody (extend Γ (FiberPathEncoding.domainPath A x y)) (FiberPathEncoding.targetBody Γ A B e x y p)) v) :
    Reindexing.Tm (Ω := Ω) Γ
      (identity (FiberPathEncoding.target Γ A B e x y p) (composite Γ A B e x y p q r) (inputPair Γ A B e x y p q r))
      (pairRecovery Γ A B e x y p q r v) :=
  pairRecoveryTyped hx hB he hy hq hp
    (hr.convert (Equal.identity (.reflexive _) (PathMapComparison.productionAt hx.family hB he hx hy hq) (.reflexive _))) hv
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.WholePair

namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.WholePair
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B e x y p t v : Expression V}

abbrev elementFirst (Γ A B e x y p t : Expression V) :=
  sigmaFirst Γ (FiberPathEncoding.domainPath A x y) (FiberPathEncoding.targetBody Γ A B e x y p) t
abbrev elementSecond (Γ A B e x y p t : Expression V) :=
  sigmaSecond Γ (FiberPathEncoding.domainPath A x y) (FiberPathEncoding.targetBody Γ A B e x y p) t
abbrev decodeElement (Γ A B e x y p t : Expression V) :=
  canonicalDecode Γ A B e x y (elementFirst Γ A B e x y p t) p (elementSecond Γ A B e x y p t)
abbrev encodeDecodeElement (Γ A B e x y p t : Expression V) :=
  FiberPathEncoding.encode Γ A B e x y p (decodeElement Γ A B e x y p t)
abbrev elementRecovery (Γ A B e x y p t v : Expression V) :=
  pairRecovery Γ A B e x y p (elementFirst Γ A B e x y p t) (elementSecond Γ A B e x y p t) v

variable (hx : Tm (Ω := Ω) Γ A x) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (ht : Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) t)

def elementFirstTyped : Tm (Ω := Ω) Γ (identity A x y) (elementFirst Γ A B e x y p t) :=
  Tm.sigmaFirst (hx.identity hy) (FiberPathEncoding.targetBodyTyped hB he hx hy hp) ht
def elementSecondTyped : Tm (Ω := Ω) Γ
    (identity (FiberPathEncoding.imagePath Γ A B e x y) (ordinaryAp Γ A B x y (elementFirst Γ A B e x y p t) e) p)
    (elementSecond Γ A B e x y p t) :=
  (Tm.sigmaSecond (hx.identity hy) (FiberPathEncoding.targetBodyTyped hB he hx hy hp) ht).convert
    (FiberPathEncoding.targetBodyAt hB he hx hy hp (elementFirstTyped hx hB he hy hp ht))
def decodeElementTyped : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) (decodeElement Γ A B e x y p t) :=
  canonicalDecodeTyped hx hB he hy (elementFirstTyped hx hB he hy hp ht) hp (elementSecondTyped hx hB he hy hp ht)
def encodeDecodeElementTyped : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) (encodeDecodeElement Γ A B e x y p t) :=
  compositeTyped hx hB he hy (elementFirstTyped hx hB he hy hp ht) hp (elementSecondTyped hx hB he hy hp ht)

/-- Uniform recovery for an arbitrary source element of K, including its dependent second coordinate. -/
def elementRecoveryTyped
    (hv : Reindexing.Tm (Ω := Ω)
      (pairwiseContext (extend Γ (FiberPathEncoding.domainPath A x y)) (FiberPathEncoding.targetBody Γ A B e x y p))
      (pairwiseBody (extend Γ (FiberPathEncoding.domainPath A x y)) (FiberPathEncoding.targetBody Γ A B e x y p)) v) :
    Reindexing.Tm (Ω := Ω) Γ
      (identity (FiberPathEncoding.target Γ A B e x y p) (encodeDecodeElement Γ A B e x y p t) t)
      (elementRecovery Γ A B e x y p t v) :=
  Reindexing.Tm.convert
    (pairRecoveryTyped hx hB he hy (elementFirstTyped hx hB he hy hp ht) hp (elementSecondTyped hx hB he hy hp ht) hv)
    (sIdentity (.reflexive _) (.reflexive _)
      (Reindexing.retain (sigmaReconstruct (hx.identity hy) (FiberPathEncoding.targetBodyTyped hB he hx hy hp) ht)))

abbrev elementRecoveryRule : Rule Sigma.signature where
  parameterCount := 9
  hypotheses := 7
  premise := ![
    term (.var 0) (.var 1) (.var 4), family (.var 0) (.var 2),
    term (extend (.var 0) (.var 1)) (subTy (.var 2) (weaken (.var 0) (.var 1))) (.var 3),
    term (.var 0) (.var 1) (.var 5),
    term (.var 0) (FiberPathEncoding.imagePath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6),
    term (.var 0) (FiberPathEncoding.target (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) (.var 7),
    term (pairwiseContext (extend (.var 0) (FiberPathEncoding.domainPath (.var 1) (.var 4) (.var 5)))
      (FiberPathEncoding.targetBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)))
      (pairwiseBody (extend (.var 0) (FiberPathEncoding.domainPath (.var 1) (.var 4) (.var 5)))
        (FiberPathEncoding.targetBody (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))) (.var 8)]
  conclusion := term (.var 0)
    (identity (FiberPathEncoding.target (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))
      (encodeDecodeElement (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) (.var 7))
    (elementRecovery (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8))

def elementRecoveryDerivation : Derivation Reindexing.theory (List.ofFn elementRecoveryRule.premise) elementRecoveryRule.conclusion := by
  have hh (i : Fin 7) : Derivation Sigma.theory (List.ofFn elementRecoveryRule.premise) (elementRecoveryRule.premise i) :=
    .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact elementRecoveryTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (Reindexing.retain (hh 6))
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.WholePair
