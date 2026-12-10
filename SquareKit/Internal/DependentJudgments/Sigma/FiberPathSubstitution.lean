import SquareKit.Internal.DependentJudgments.Sigma.MapReindexing
import SquareKit.Internal.DependentJudgments.Sigma.FiberPathEncoding

/-! Substitution of the canonical map fiber, its endpoints and their path family. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathSubstitution
open GuardedTheory MapReindexing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A B e x y p σ : Expression V}
local notation "SEqual" => Reindexing.Equal (Ω := Ω)
private def recipe {T : Theory Sigma.signature} {W : Type} (t : Expression W) (a b : W → Expression V)
    (h : ∀ w, Derivation T Ω (.eq (a w) (b w))) : Derivation T Ω (.eq (t.subst a) (t.subst b)) := by
  induction t with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih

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

abbrev pulledMap (Δ A e σ : Expression V) := subTm e (lift Δ A σ)
variable (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hs : Sub (Ω := Ω) Δ Γ σ)

def imageSub {z : Expression V} (hz : Tm (Ω := Ω) Γ A z) : Equal (Ω := Ω)
    (subTm (ordinaryApply Γ A z e) σ)
    (ordinaryApply Δ (subTy A σ) (subTm z σ) (pulledMap Δ A e σ)) :=
  (applySub hz.family he hz hs).transitive (applyPulled hz.family he hs (hz.substitute hs)).symmetric

def liftOver : Equal (Ω := Ω) (comp (weaken Γ A) (lift Δ A σ)) (comp σ (weaken Δ (subTy A σ))) :=
  hx.family.weakenPair (hs.comp (hx.family.substitute hs).weaken)
    ((hx.family.substitute hs).generic.convert (hx.family.subComp hs (hx.family.substitute hs).weaken))

def bodyTypeSub : Equal (Ω := Ω) (subTy (subTy B (weaken Γ A)) (lift Δ A σ))
    (subTy (subTy B σ) (weaken Δ (subTy A σ))) :=
  (hB.subComp hx.family.weaken (InjectiveFiber.liftSub hx.family hs)).transitive
    ((Equal.subTy (.reflexive _) (liftOver hx hs)).transitive (hB.subComp hs (hx.family.substitute hs).weaken).symmetric)
def bodyImageSub : Equal (Ω := Ω)
    (subTm (subTm (ordinaryApply Γ A y e) (weaken Γ A)) (lift Δ A σ))
    (subTm (ordinaryApply Δ (subTy A σ) (subTm y σ) (pulledMap Δ A e σ)) (weaken Δ (subTy A σ))) :=
  ((applyTyped hB he hy).subComp hx.family.weaken (InjectiveFiber.liftSub hx.family hs)).transitive
    ((Equal.subTm (.reflexive _) (liftOver hx hs)).transitive
      (((applyTyped hB he hy).subComp hs (hx.family.substitute hs).weaken).symmetric.transitive
        (Equal.subTm (imageSub he hs hy) (.reflexive _))))

def bodySub : Equal (Ω := Ω) (subTy (FiberPathEncoding.body Γ A B e y) (lift Δ A σ))
    (FiberPathEncoding.body Δ (subTy A σ) (subTy B σ) (pulledMap Δ A e σ) (subTm y σ)) :=
  (he.identitySub ((applyTyped hB he hy).substitute hx.family.weaken) (InjectiveFiber.liftSub hx.family hs)).transitive
    (Equal.identity (bodyTypeSub hB hx hs) (.reflexive _) (bodyImageSub hB he hx hy hs))
def fiberSub : SEqual (subTy (FiberPathEncoding.fiber Γ A B e y) σ)
    (FiberPathEncoding.fiber Δ (subTy A σ) (subTy B σ) (pulledMap Δ A e σ) (subTm y σ)) :=
  (Reindexing.Ty.sigmaSub (Reindexing.retain hx.family) (Reindexing.retain (FiberPathEncoding.bodyTyped hB he hx hy))
    (Reindexing.retain hs)).transitive (sSigma (.reflexive _) (Reindexing.retain (bodySub hB he hx hy hs)))
def leftSub : SEqual (subTm (FiberPathEncoding.left Γ A B e x y p) σ)
    (FiberPathEncoding.left Δ (subTy A σ) (subTy B σ) (pulledMap Δ A e σ) (subTm x σ) (subTm y σ) (subTm p σ)) :=
  (Reindexing.Tm.pairReindex (Reindexing.retain hx.family) (Reindexing.retain (FiberPathEncoding.bodyTyped hB he hx hy))
    (Reindexing.retain hx) (Reindexing.retain (hp.convert (FiberPathEncoding.bodyAt hB he hx hy hx).symmetric)) (Reindexing.retain hs)).transitive
      (sPair (.reflexive _) (.reflexive _) (Reindexing.retain (bodySub hB he hx hy hs)) (.reflexive _) (.reflexive _))
def rightSub : SEqual (subTm (FiberPathEncoding.right Γ A B e y) σ)
    (FiberPathEncoding.right Δ (subTy A σ) (subTy B σ) (pulledMap Δ A e σ) (subTm y σ)) :=
  (Reindexing.Tm.pairReindex (Reindexing.retain hx.family) (Reindexing.retain (FiberPathEncoding.bodyTyped hB he hx hy))
    (Reindexing.retain hy) (Reindexing.retain ((applyTyped hB he hy).reflexivity.convert (FiberPathEncoding.bodyAt hB he hx hy hy).symmetric)) (Reindexing.retain hs)).transitive
      (sPair (.reflexive _) (.reflexive _) (Reindexing.retain (bodySub hB he hx hy hs)) (.reflexive _)
        (Reindexing.retain ((reflSub (applyTyped hB he hy) hs).transitive (eqRefl (.reflexive _) (imageSub he hs hy)))))

/-- Actual canonical fiber-path source under any source substitution. -/
def sourceSub : SEqual (subTy (FiberPathEncoding.source Γ A B e x y p) σ)
    (FiberPathEncoding.source Δ (subTy A σ) (subTy B σ) (pulledMap Δ A e σ) (subTm x σ) (subTm y σ) (subTm p σ)) :=
  (Reindexing.retain ((FiberPathEncoding.leftTyped hB he hx hy hp).identitySub (FiberPathEncoding.rightTyped hB he hx hy) hs)).transitive
    (sIdentity (fiberSub hB he hx hy hs) (leftSub hB he hx hy hp hs) (rightSub hB he hx hy hs))

/-- Pulled image path p has the canonical pulled endpoint type. -/
def pathTyped : Tm (Ω := Ω) Δ
    (FiberPathEncoding.imagePath Δ (subTy A σ) (subTy B σ) (pulledMap Δ A e σ) (subTm x σ) (subTm y σ)) (subTm p σ) :=
  (hp.substitute hs).convert
    (((applyTyped hB he hx).identitySub (applyTyped hB he hy) hs).transitive
      (Equal.identity (.reflexive _) (imageSub he hs hx) (imageSub he hs hy)))
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathSubstitution
