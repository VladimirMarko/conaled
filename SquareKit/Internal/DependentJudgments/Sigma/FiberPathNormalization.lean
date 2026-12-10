import SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
import SquareKit.Internal.DependentJudgments.Sigma.FiberSquare

/-! Stable Sigma normalization identifies the decoded path with its canonical fiber. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
open GuardedTheory FiberSquare MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A B e x y q p r σ τ : Expression V}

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

private def eqWeaken {A' : Expression V} (h : Equal (Ω := Ω) A A') :
    Equal (Ω := Ω) (weaken Γ A) (weaken Γ A') :=
  Derivation.congruence (T := Sigma.theory) (.inl (.inl .weaken))
    (Fin.cases (.reflexive _) (Fin.cases h (fun i => nomatch i)))

variable (hx : Tm (Ω := Ω) Γ A x) (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hy : Tm (Ω := Ω) Γ A y) (hq : Tm (Ω := Ω) Γ (identity A x y) q)

abbrev endpointLift (Γ A x y q : Expression V) := lift Γ (ar Γ A x) (endpoint Γ A x y q)
def endpointLiftTyped : Sub (Ω := Ω) (extend Γ (subTy (ar Γ A x) (endpoint Γ A x y q)))
    (extend (path A x) (ar Γ A x)) (endpointLift Γ A x y q) :=
  InjectiveFiber.liftSub (arTyped hx) (hx.endpoint hy hq)

def endpointLiftOver : Equal (Ω := Ω)
    (comp (weaken (path A x) (ar Γ A x)) (endpointLift Γ A x y q))
    (comp (endpoint Γ A x y q) (weaken Γ (subTy (ar Γ A x) (endpoint Γ A x y q)))) := by
  have hAr := arTyped hx
  have hs := hx.endpoint hy hq
  have hArs := hAr.substitute hs
  exact hAr.weakenPair (hs.comp hArs.weaken) (hArs.generic.convert (hAr.subComp hs hArs.weaken))

def mapEndpoint : Equal (Ω := Ω) (subTm (er Γ A x e) (endpointLift Γ A x y q)) e :=
  (he.subComp (InjectiveFiber.liftSub hx.family (baseTyped hx)) (endpointLiftTyped hx hy hq)).transitive
    ((Equal.subTm (.reflexive _) ((PathMapComparison.liftComp (baseTyped hx) (hx.endpoint hy hq) hx.family).transitive
      ((liftCongr (baseEndpoint hx hy hq)).transitive (PathMapComparison.liftId hx.family)))).transitive he.subId)

def bodyTypeEndpoint : Equal (Ω := Ω)
    (subTy (subTy (br Γ A B x) (weaken (path A x) (ar Γ A x))) (endpointLift Γ A x y q))
    (subTy B (weaken Γ A)) := by
  have hb := brTyped hx hB
  have hw := (arTyped hx).weaken
  have hs := hx.endpoint hy hq
  have hl := endpointLiftTyped hx hy hq
  have hw' := ((arTyped hx).substitute hs).weaken
  exact (hb.subComp hw hl).transitive
    ((Equal.subTy (.reflexive _) (endpointLiftOver hx hy hq)).transitive
      ((hb.subComp hs hw').symmetric.transitive
        (Equal.subTy (baseTypeEndpoint hx hy hq hB) (eqWeaken (baseTypeEndpoint hx hy hq hx.family)))))

def bodyImageEndpoint : Equal (Ω := Ω)
    (subTm (subTm (image Γ A x e) (weaken (path A x) (ar Γ A x))) (endpointLift Γ A x y q))
    (subTm (ordinaryApply Γ A y e) (weaken Γ A)) := by
  have hi := imageTyped hx hB he
  have hw := (arTyped hx).weaken
  have hs := hx.endpoint hy hq
  have hl := endpointLiftTyped hx hy hq
  have hw' := ((arTyped hx).substitute hs).weaken
  exact (hi.subComp hw hl).transitive
    ((Equal.subTm (.reflexive _) (endpointLiftOver hx hy hq)).transitive
      ((hi.subComp hs hw').symmetric.transitive
        (Equal.subTm (imageEndpoint hx he hy hq) (eqWeaken (baseTypeEndpoint hx hy hq hx.family)))))

def bodyEndpoint : Equal (Ω := Ω)
    (subTy (body Γ A B x e) (endpointLift Γ A x y q))
    (InjectiveFiber.fiberBody Γ A B e (ordinaryApply Γ A y e)) :=
  ((erTyped hx hB he).identitySub ((imageTyped hx hB he).substitute (arTyped hx).weaken) (endpointLiftTyped hx hy hq)).transitive
    (Equal.identity (bodyTypeEndpoint hx hB hy hq) (mapEndpoint hx he hy hq) (bodyImageEndpoint hx hB he hy hq))

def movingEndpoint : Equal (Ω := Ω) (subTm (moving Γ A x) (endpoint Γ A x y q)) y :=
  (hx.family.generic.subComp hx.pathProjection (hx.endpoint hy hq)).transitive
    ((Equal.subTm (.reflexive _) (hx.endpointProjection hy hq)).transitive hy.sectionGeneric)
def rightProofEndpoint : Equal (Ω := Ω) (subTm (rightProof Γ A B x e) (endpoint Γ A x y q))
    (reflexivity B (ordinaryApply Γ A y e)) :=
  (reflSub (imageTyped hx hB he) (hx.endpoint hy hq)).transitive
    (eqRefl (baseTypeEndpoint hx hy hq hB) (imageEndpoint hx he hy hq))

section Stable
local notation "SEqual" => Reindexing.Equal (Ω := Ω)
private def sSigma {A A' B B' : Expression V} (ha : SEqual A A') (hb : SEqual B B') :
    SEqual (sigma A B) (sigma A' B') :=
  Derivation.congruence (T := Reindexing.theory) (.inr .sigma) (Fin.cases ha (Fin.cases hb (fun i => nomatch i)))
private def sIdentity {A A' x x' y y' : Expression V} (ha : SEqual A A') (hx : SEqual x x') (hy : SEqual y y') :
    SEqual (identity A x y) (identity A' x' y') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inr .identity)) (Fin.cases ha (Fin.cases hx (Fin.cases hy (fun i => nomatch i))))
private def sPair {g g' a a' b b' x x' y y' : Expression V}
    (hg : SEqual g g') (ha : SEqual a a') (hb : SEqual b b') (hx : SEqual x x') (hy : SEqual y y') :
    SEqual (Sigma.pair g a b x y) (Sigma.pair g' a' b' x' y') := by
  have hh := recipe (Sigma.pair (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) : Expression (Fin 5))
    ![g,a,b,x,y] ![g',a',b',x',y'] (Fin.cases hg (Fin.cases ha (Fin.cases hb (Fin.cases hx (Fin.cases hy (fun i => nomatch i))))))
  convert hh using 1
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)

abbrev canonicalBody (Γ A B e y : Expression V) := InjectiveFiber.fiberBody Γ A B e (ordinaryApply Γ A y e)
abbrev canonicalFiber (Γ A B e y : Expression V) := sigma A (canonicalBody Γ A B e y)
abbrev canonicalLeft (Γ A B e x y p : Expression V) := Sigma.pair Γ A (canonicalBody Γ A B e y) x p
abbrev canonicalRight (Γ A B e y : Expression V) := Sigma.pair Γ A (canonicalBody Γ A B e y) y (reflexivity B (ordinaryApply Γ A y e))

/-- This normalization uses the admitted Sigma stability extension explicitly. -/
def canonicalFiberEq : SEqual (fiberAtEndpoint Γ A B x y q e) (canonicalFiber Γ A B e y) :=
  (Reindexing.Ty.sigmaSub (Reindexing.retain (arTyped hx)) (Reindexing.retain (bodyTyped hx hB he))
    (Reindexing.retain (hx.endpoint hy hq))).transitive
    (sSigma (Reindexing.retain (baseTypeEndpoint hx hy hq hx.family)) (Reindexing.retain (bodyEndpoint hx hB he hy hq)))

def canonicalDiagonalLeftEq : SEqual (subTm (left Γ A B x e) (endpoint Γ A x y q))
    (canonicalLeft Γ A B e x y (ordinaryAp Γ A B x y q e)) :=
  (Reindexing.Tm.pairReindex (Reindexing.retain (arTyped hx)) (Reindexing.retain (bodyTyped hx hB he))
    (Reindexing.retain (fixedTyped hx)) (Reindexing.retain (leftProofTyped hx hB he)) (Reindexing.retain (hx.endpoint hy hq))).transitive
    (sPair (.reflexive _) (Reindexing.retain (baseTypeEndpoint hx hy hq hx.family))
      (Reindexing.retain (bodyEndpoint hx hB he hy hq)) (Reindexing.retain (baseTermEndpoint hx hy hq hx)) (.reflexive _))

def canonicalRightEq : SEqual (subTm (right Γ A B x e) (endpoint Γ A x y q)) (canonicalRight Γ A B e y) :=
  (Reindexing.Tm.pairReindex (Reindexing.retain (arTyped hx)) (Reindexing.retain (bodyTyped hx hB he))
    (Reindexing.retain (movingTyped hx)) (Reindexing.retain (rightProofTyped hx hB he)) (Reindexing.retain (hx.endpoint hy hq))).transitive
    (sPair (.reflexive _) (Reindexing.retain (baseTypeEndpoint hx hy hq hx.family))
      (Reindexing.retain (bodyEndpoint hx hB he hy hq)) (Reindexing.retain (movingEndpoint hx hy hq))
      (Reindexing.retain (rightProofEndpoint hx hB he hy hq)))

def canonicalDiagonalTyped : Reindexing.Tm (Ω := Ω) Γ
    (identity (canonicalFiber Γ A B e y) (canonicalLeft Γ A B e x y (ordinaryAp Γ A B x y q e)) (canonicalRight Γ A B e y))
    (subTm (diagonal Γ A B x e) (endpoint Γ A x y q)) :=
  Reindexing.Tm.convert (Reindexing.retain ((diagonalTyped hx hB he).substitute (hx.endpoint hy hq)))
    ((Reindexing.retain ((leftTyped hx hB he).identitySub (rightTyped hx hB he) (hx.endpoint hy hq))).transitive
      (sIdentity (canonicalFiberEq hx hB he hy hq) (canonicalDiagonalLeftEq hx hB he hy hq) (canonicalRightEq hx hB he hy hq)))

private def stableCut {n : Nat} (prem : Fin n → Judgment V) {out : Judgment V}
    (proof : Derivation Sigma.theory (List.ofFn prem) out)
    (h : ∀ i, Derivation Reindexing.theory Ω (prem i)) : Derivation Reindexing.theory Ω out :=
  (Reindexing.retain proof).cut (by
    classical
    intro p hp
    let i := Classical.choose (List.mem_ofFn.mp hp)
    have hi : prem i = p := Classical.choose_spec (List.mem_ofFn.mp hp)
    exact hi ▸ h i)

private def stableReplace {P F l z u d : Expression V}
    (hP : Reindexing.Ty (Ω := Ω) Γ P) (hF : Reindexing.Ty (Ω := Ω) Γ F)
    (hl : Reindexing.Tm (Ω := Ω) (extend Γ P) (subTy F (weaken Γ P)) l)
    (hz : Reindexing.Tm (Ω := Ω) Γ F z)
    (hu : Reindexing.Tm (Ω := Ω) Γ P u) (hp : Reindexing.Tm (Ω := Ω) Γ P p)
    (hr : Reindexing.Tm (Ω := Ω) Γ (identity P u p) r)
    (hd : Reindexing.Tm (Ω := Ω) Γ (identity F (ordinaryApply Γ P u l) z) d) :
    Reindexing.Tm (Ω := Ω) Γ (identity F (ordinaryApply Γ P p l) z) (replace Γ P F l z u p r d) := by
  let prem : Fin 8 → Judgment V := ![family Γ P, family Γ F,
    term (extend Γ P) (subTy F (weaken Γ P)) l, term Γ F z,
    term Γ P u, term Γ P p, term Γ (identity P u p) r,
    term Γ (identity F (ordinaryApply Γ P u l) z) d]
  have hh (i : Fin 8) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (replaceTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (hh 6) (hh 7))
    (Fin.cases hP (Fin.cases hF (Fin.cases hl (Fin.cases hz (Fin.cases hu (Fin.cases hp (Fin.cases hr (Fin.cases hd (fun i => nomatch i)))))))))

private def stableReplaceRefl {P F l z u d : Expression V}
    (hP : Reindexing.Ty (Ω := Ω) Γ P) (hF : Reindexing.Ty (Ω := Ω) Γ F)
    (hl : Reindexing.Tm (Ω := Ω) (extend Γ P) (subTy F (weaken Γ P)) l)
    (hz : Reindexing.Tm (Ω := Ω) Γ F z) (hu : Reindexing.Tm (Ω := Ω) Γ P u)
    (hd : Reindexing.Tm (Ω := Ω) Γ (identity F (ordinaryApply Γ P u l) z) d) :
    SEqual (replace Γ P F l z u u (reflexivity P u) d) d := by
  let prem : Fin 6 → Judgment V := ![family Γ P, family Γ F,
    term (extend Γ P) (subTy F (weaken Γ P)) l, term Γ F z,
    term Γ P u, term Γ (identity F (ordinaryApply Γ P u l) z) d]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (replaceRefl (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hP (Fin.cases hF (Fin.cases hl (Fin.cases hz (Fin.cases hu (Fin.cases hd (fun i => nomatch i)))))))

abbrev canonicalP (Γ A B e x y : Expression V) := pointFiber Γ A (canonicalBody Γ A B e y) x
abbrev canonicalInsert (Γ A B e x y : Expression V) := insert Γ A (canonicalBody Γ A B e y) x
abbrev canonicalDecode (Γ A B e x y q p r : Expression V) :=
  replace Γ (canonicalP Γ A B e x y) (canonicalFiber Γ A B e y) (canonicalInsert Γ A B e x y)
    (canonicalRight Γ A B e y) (ordinaryAp Γ A B x y q e) p r (subTm (diagonal Γ A B x e) (endpoint Γ A x y q))

def canonicalBodyTyped : Ty (Ω := Ω) (extend Γ A) (canonicalBody Γ A B e y) :=
  InjectiveFiber.fiberBodyType hx.family hB he (applyTyped hB he hy)
def canonicalPEq : Equal (Ω := Ω) (canonicalP Γ A B e x y)
    (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) :=
  fiberAt hx.family hB he (applyTyped hB he hy) hx

def canonicalRightTyped : Tm (Ω := Ω) Γ (canonicalFiber Γ A B e y) (canonicalRight Γ A B e y) :=
  Tm.pair hx.family (canonicalBodyTyped hx hB he hy) hy
    ((applyTyped hB he hy).reflexivity.convert (fiberAt hx.family hB he (applyTyped hB he hy) hy).symmetric)

def canonicalUTyped : Tm (Ω := Ω) Γ (canonicalP Γ A B e x y) (ordinaryAp Γ A B x y q e) :=
  (Tm.ordinaryAp hB he hx hy hq).convert (canonicalPEq hx hB he hy).symmetric

def canonicalDiagonalInsert : Reindexing.Tm (Ω := Ω) Γ
    (identity (canonicalFiber Γ A B e y)
      (ordinaryApply Γ (canonicalP Γ A B e x y) (ordinaryAp Γ A B x y q e) (canonicalInsert Γ A B e x y))
      (canonicalRight Γ A B e y)) (subTm (diagonal Γ A B x e) (endpoint Γ A x y q)) :=
  Reindexing.Tm.convert (canonicalDiagonalTyped hx hB he hy hq)
    (sIdentity (.reflexive _) (Reindexing.retain (insertAt hx.family (canonicalBodyTyped hx hB he hy) hx (canonicalUTyped hx hB he hy hq))).symmetric (.reflexive _))

/-- The full decoder lands in the canonical fixed fiber, including its literal pair endpoints. -/
def canonicalDecodeTyped
    (hp : Tm (Ω := Ω) Γ (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) p)
    (hr : Tm (Ω := Ω) Γ (identity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) (ordinaryAp Γ A B x y q e) p) r) :
    Reindexing.Tm (Ω := Ω) Γ
      (identity (canonicalFiber Γ A B e y) (canonicalLeft Γ A B e x y p) (canonicalRight Γ A B e y))
      (canonicalDecode Γ A B e x y q p r) := by
  have hD := canonicalBodyTyped hx hB he hy
  have hP := hD.substitute hx.section
  have hF := hx.family.sigma hD
  have hl := insertTyped hx.family hD hx
  have hp' := hp.convert (canonicalPEq hx hB he hy).symmetric
  have hr' := hr.convert (Equal.identity (canonicalPEq hx hB he hy).symmetric (.reflexive _) (.reflexive _))
  have out := stableReplace (Reindexing.retain hP) (Reindexing.retain hF) (Reindexing.retain hl)
    (Reindexing.retain (canonicalRightTyped hx hB he hy)) (Reindexing.retain (canonicalUTyped hx hB he hy hq))
    (Reindexing.retain hp') (Reindexing.retain hr') (canonicalDiagonalInsert hx hB he hy hq)
  exact Reindexing.Tm.convert out (sIdentity (.reflexive _) (Reindexing.retain (insertAt hx.family hD hx hp')) (.reflexive _))

def canonicalDecodeRefl : SEqual
    (canonicalDecode Γ A B e x y q (ordinaryAp Γ A B x y q e)
      (reflexivity (canonicalP Γ A B e x y) (ordinaryAp Γ A B x y q e)))
    (subTm (diagonal Γ A B x e) (endpoint Γ A x y q)) :=
  stableReplaceRefl (Reindexing.retain ((canonicalBodyTyped hx hB he hy).substitute hx.section))
    (Reindexing.retain (hx.family.sigma (canonicalBodyTyped hx hB he hy)))
    (Reindexing.retain (insertTyped hx.family (canonicalBodyTyped hx hB he hy) hx))
    (Reindexing.retain (canonicalRightTyped hx hB he hy)) (Reindexing.retain (canonicalUTyped hx hB he hy hq))
    (canonicalDiagonalInsert hx hB he hy hq)

/-- Canonical target and exact production action are both connected by source equations. -/
def canonicalProductionDecodeTyped
    (hp : Tm (Ω := Ω) Γ (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) p)
    (hr : Tm (Ω := Ω) Γ (identity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e))
      (subTm (PathMap.action Γ A B e) (PathMapComparison.point Γ A x y q)) p) r) :
    Reindexing.Tm (Ω := Ω) Γ
      (identity (canonicalFiber Γ A B e y) (canonicalLeft Γ A B e x y p) (canonicalRight Γ A B e y))
      (canonicalDecode Γ A B e x y q p r) :=
  canonicalDecodeTyped hx hB he hy hq hp
    (hr.convert (Equal.identity (.reflexive _) (PathMapComparison.productionAt hx.family hB he hx hy hq) (.reflexive _)))
private def sRefl {A A' t t' : Expression V} (ha : SEqual A A') (ht : SEqual t t') :
    SEqual (reflexivity A t) (reflexivity A' t') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inr .reflexivity))
    (Fin.cases ha (Fin.cases ht (fun i => nomatch i)))
private def sSubTy {A A' σ σ' : Expression V} (ha : SEqual A A') (hs : SEqual σ σ') :
    SEqual (subTy A σ) (subTy A' σ') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inl .subTy))
    (Fin.cases ha (Fin.cases hs (fun i => nomatch i)))
private def sPairSub {A A' σ σ' t t' : Expression V}
    (ha : SEqual A A') (hs : SEqual σ σ') (ht : SEqual t t') :
    SEqual (pairSub A σ t) (pairSub A' σ' t') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inl .pair))
    (Fin.cases ha (Fin.cases hs (Fin.cases ht (fun i => nomatch i))))
private def sDecodeArgs {p' r' : Expression V} (hp : SEqual p p') (hr : SEqual r r') :
    SEqual (canonicalDecode Γ A B e x y q p r) (canonicalDecode Γ A B e x y q p' r') :=
  Reindexing.Equal.subTm (.reflexive _)
    (sPairSub (.reflexive _) (sPairSub (.reflexive _) (.reflexive _) hp) hr)

def canonicalDiagonalRefl : SEqual
    (subTm (diagonal Γ A B x e) (endpoint Γ A x x (reflexivity A x)))
    (reflexivity (canonicalFiber Γ A B e x) (canonicalRight Γ A B e x)) :=
  (Reindexing.retain ((Equal.subTm (.reflexive _) hx.rootDef.symmetric).transitive (diagonalBeta hx hB he))).transitive
    (sRefl ((sSubTy (.reflexive _) (Reindexing.retain hx.rootDef)).transitive (canonicalFiberEq hx hB he hx hx.reflexivity))
      ((Reindexing.Equal.subTm (.reflexive _) (Reindexing.retain hx.rootDef)).transitive (canonicalRightEq hx hB he hx hx.reflexivity)))

/-- Both J steps compute to reflexivity in the canonical fixed fiber. -/
def canonicalDecodeBeta : SEqual
    (canonicalDecode Γ A B e x x (reflexivity A x)
      (reflexivity B (ordinaryApply Γ A x e))
      (reflexivity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A x e))
        (reflexivity B (ordinaryApply Γ A x e))))
    (reflexivity (canonicalFiber Γ A B e x) (canonicalRight Γ A B e x)) := by
  have hap := Reindexing.retain (PathMapComparison.ordinaryApRefl hB he hx)
  have hp := Reindexing.retain (canonicalPEq hx hB he hx)
  exact (sDecodeArgs hap (sRefl hp hap)).symmetric.transitive
    ((canonicalDecodeRefl hx hB he hx hx.reflexivity).transitive (canonicalDiagonalRefl hx hB he))

def canonicalLeftTyped (hp : Tm (Ω := Ω) Γ (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) p) :
    Tm (Ω := Ω) Γ (canonicalFiber Γ A B e y) (canonicalLeft Γ A B e x y p) :=
  Tm.pair hx.family (canonicalBodyTyped hx hB he hy) hx (hp.convert (canonicalPEq hx hB he hy).symmetric)
def canonicalFirstLeft (hp : Tm (Ω := Ω) Γ (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) p) :
    Equal (Ω := Ω) (ordinaryApply Γ (canonicalFiber Γ A B e y) (canonicalLeft Γ A B e x y p)
      (firstBody Γ A (canonicalBody Γ A B e y))) x :=
  (firstBodyAt hx.family (canonicalBodyTyped hx hB he hy) (canonicalLeftTyped hx hB he hy hp)).transitive
    (sigmaFirstPair hx.family (canonicalBodyTyped hx hB he hy) hx (hp.convert (canonicalPEq hx hB he hy).symmetric))
def canonicalFirstRight : Equal (Ω := Ω)
    (ordinaryApply Γ (canonicalFiber Γ A B e y) (canonicalRight Γ A B e y) (firstBody Γ A (canonicalBody Γ A B e y))) y :=
  (firstBodyAt hx.family (canonicalBodyTyped hx hB he hy) (canonicalRightTyped hx hB he hy)).transitive
    (sigmaFirstPair hx.family (canonicalBodyTyped hx hB he hy) hy
      ((applyTyped hB he hy).reflexivity.convert (canonicalPEq hy hB he hy).symmetric))

private def stableAp {C t : Expression V}
    (hC : Reindexing.Ty (Ω := Ω) Γ C)
    (ht : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy C (weaken Γ A)) t)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hq : Reindexing.Tm (Ω := Ω) Γ (identity A x y) q) :
    Reindexing.Tm (Ω := Ω) Γ (identity C (ordinaryApply Γ A x t) (ordinaryApply Γ A y t))
      (ordinaryAp Γ A C x y q t) := by
  let prem : Fin 5 → Judgment V := ![family Γ C, term (extend Γ A) (subTy C (weaken Γ A)) t,
    term Γ A x, term Γ A y, term Γ (identity A x y) q]
  have hh (i : Fin 5) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (Tm.ordinaryAp (hh 0) (hh 1) (hh 2) (hh 3) (hh 4))
    (Fin.cases hC (Fin.cases ht (Fin.cases hx (Fin.cases hy (Fin.cases hq (fun i => nomatch i))))))
private def stableIdentity {a b : Expression V}
    (ha : Reindexing.Tm (Ω := Ω) Γ A a) (hb : Reindexing.Tm (Ω := Ω) Γ A b) :
    Reindexing.Ty (Ω := Ω) Γ (identity A a b) := by
  let prem : Fin 2 → Judgment V := ![term Γ A a,term Γ A b]
  have hh (i : Fin 2) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact stableCut prem (Tm.identity (hh 0) (hh 1)) (Fin.cases ha (Fin.cases hb (fun i => nomatch i)))

abbrev firstProjected (Γ A B e x y q p r : Expression V) :=
  ordinaryAp Γ (canonicalFiber Γ A B e y) A (canonicalLeft Γ A B e x y p) (canonicalRight Γ A B e y)
    (canonicalDecode Γ A B e x y q p r) (firstBody Γ A (canonicalBody Γ A B e y))
abbrev firstRecoveryType (Γ A B e x y q p r : Expression V) :=
  identity (identity A x y) (firstProjected Γ A B e x y q p r) q

def firstProjectedTyped
    (hp : Tm (Ω := Ω) Γ (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) p)
    (hr : Tm (Ω := Ω) Γ (identity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) (ordinaryAp Γ A B x y q e) p) r) :
    Reindexing.Tm (Ω := Ω) Γ (identity A x y) (firstProjected Γ A B e x y q p r) :=
  Reindexing.Tm.convert
    (stableAp (Reindexing.retain hx.family) (Reindexing.retain (firstBodyTyped hx.family (canonicalBodyTyped hx hB he hy)))
      (Reindexing.retain (canonicalLeftTyped hx hB he hy hp)) (Reindexing.retain (canonicalRightTyped hx hB he hy))
      (canonicalDecodeTyped hx hB he hy hq hp hr))
    (sIdentity (.reflexive _) (Reindexing.retain (canonicalFirstLeft hx hB he hy hp)) (Reindexing.retain (canonicalFirstRight hx hB he hy)))

/-- This is the exact outstanding recovery family, not an inhabitant of it. -/
def firstRecoveryTypeTyped
    (hp : Tm (Ω := Ω) Γ (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) p)
    (hr : Tm (Ω := Ω) Γ (identity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A y e)) (ordinaryAp Γ A B x y q e) p) r) :
    Reindexing.Ty (Ω := Ω) Γ (firstRecoveryType Γ A B e x y q p r) :=
  stableIdentity (firstProjectedTyped hx hB he hy hq hp hr) (Reindexing.retain hq)

private def sApProof {C t q' : Expression V} (h : SEqual q q') :
    SEqual (ordinaryAp Γ A C x y q t) (ordinaryAp Γ A C x y q' t) := by
  let prem : Fin 1 → Judgment V := ![.eq q q']
  have hh : Equal (Ω := List.ofFn prem) q q' := .hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)
  exact stableCut prem
    (PathMapComparison.apCongr (.reflexive _) (.reflexive _) (.reflexive _) (.reflexive _) (.reflexive _) hh (.reflexive _))
    (Fin.cases h (fun i => nomatch i))

/-- The first-projection recovery equation computes at the double-reflexive input. -/
def firstProjectedBeta : SEqual
    (firstProjected Γ A B e x x (reflexivity A x) (reflexivity B (ordinaryApply Γ A x e))
      (reflexivity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A x e)) (reflexivity B (ordinaryApply Γ A x e))))
    (reflexivity A x) :=
  (sApProof (canonicalDecodeBeta hx hB he)).transitive
    ((Reindexing.retain (PathMapComparison.ordinaryApRefl hx.family
      (firstBodyTyped hx.family (canonicalBodyTyped hx hB he hx)) (canonicalRightTyped hx hB he hx))).transitive
      (sRefl (.reflexive _) (Reindexing.retain (canonicalFirstRight hx hB he hx))))

/-- Checked base case only; the general recovery inhabitant is still required. -/
def firstRecoveryBeta : Reindexing.Tm (Ω := Ω) Γ
    (firstRecoveryType Γ A B e x x (reflexivity A x) (reflexivity B (ordinaryApply Γ A x e))
      (reflexivity (identity B (ordinaryApply Γ A x e) (ordinaryApply Γ A x e)) (reflexivity B (ordinaryApply Γ A x e))))
    (reflexivity (identity A x x) (reflexivity A x)) :=
  Reindexing.Tm.convert (Reindexing.retain hx.reflexivity.reflexivity)
    (sIdentity (.reflexive _) (firstProjectedBeta hx hB he).symmetric (.reflexive _))

end Stable
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding
