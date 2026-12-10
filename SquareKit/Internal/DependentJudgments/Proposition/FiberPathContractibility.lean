import SquareKit.Internal.DependentJudgments.Sigma.FiberPathRecovery
import SquareKit.Internal.DependentJudgments.Sigma.FiberPathClosure
import SquareKit.Internal.DependentJudgments.Sigma.Retract
import SquareKit.Internal.DependentJudgments.Proposition.Retract
import SquareKit.Internal.DependentJudgments.Proposition.Reindexing

/-! Contractibility transferred through the actual closed path-fiber encoder and decoder. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.Closure
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A B e x y p t a v σ : Expression V}
local notation "SEqual" => Reindexing.Equal (Ω := Ω)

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

private def cutStable {n : Nat} (prem : Fin n → Judgment V) {out : Judgment V}
    (proof : Derivation Reindexing.theory (List.ofFn prem) out)
    (h : ∀ i, Derivation Reindexing.theory Ω (prem i)) : Derivation Reindexing.theory Ω out :=
  proof.cut (by
    classical
    intro p hp
    let i := Classical.choose (List.mem_ofFn.mp hp)
    have hi : prem i = p := Classical.choose_spec (List.mem_ofFn.mp hp)
    exact hi ▸ h i)
private def stableDecodeElement
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hB : Reindexing.Ty (Ω := Ω) Γ B)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (ht : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) t) :
    Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) (WholePair.decodeElement Γ A B e x y p t) := by
  let prem : Fin 6 → Judgment V := ![term Γ A x,family Γ B,term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A y,term Γ (FiberPathEncoding.imagePath Γ A B e x y) p,term Γ (FiberPathEncoding.target Γ A B e x y p) t]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (WholePair.decodeElementTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hx (Fin.cases hB (Fin.cases he (Fin.cases hy (Fin.cases hp (Fin.cases ht (fun i => nomatch i)))))))

abbrev firstElementRecovery (Γ A B e x y p t : Expression V) :=
  canonicalRecovery Γ A B e x y (WholePair.elementFirst Γ A B e x y p t) p (WholePair.elementSecond Γ A B e x y p t)
private def stableFirstElementRecovery
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hB : Reindexing.Ty (Ω := Ω) Γ B)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (ht : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) t) :
    Reindexing.Tm (Ω := Ω) Γ (identity (FiberPathEncoding.domainPath A x y)
      (FiberPathEncoding.firstAction Γ A B e x y p (WholePair.decodeElement Γ A B e x y p t))
      (WholePair.elementFirst Γ A B e x y p t)) (firstElementRecovery Γ A B e x y p t) := by
  let prem : Fin 6 → Judgment V := ![term Γ A x,family Γ B,term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A y,term Γ (FiberPathEncoding.imagePath Γ A B e x y) p,term Γ (FiberPathEncoding.target Γ A B e x y p) t]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have d := canonicalRecoveryTyped (hh 0) (hh 1) (hh 2) (hh 3)
    (WholePair.elementFirstTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5)) (hh 4)
    (WholePair.elementSecondTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
  exact cutStable prem d
    (Fin.cases hx (Fin.cases hB (Fin.cases he (Fin.cases hy (Fin.cases hp (Fin.cases ht (fun i => nomatch i)))))))

abbrev pulledSource (_Γ Δ A B e x y p σ : Expression V) :=
  FiberPathEncoding.source Δ (subTy A σ) (subTy B σ) (FiberPathSubstitution.pulledMap Δ A e σ) (subTm x σ) (subTm y σ) (subTm p σ)
abbrev pulledTarget (_Γ Δ A B e x y p σ : Expression V) :=
  FiberPathEncoding.target Δ (subTy A σ) (subTy B σ) (FiberPathSubstitution.pulledMap Δ A e σ) (subTm x σ) (subTm y σ) (subTm p σ)
abbrev decodeAt (_Γ Δ A B e x y p σ t : Expression V) :=
  WholePair.decodeElement Δ (subTy A σ) (subTy B σ) (FiberPathSubstitution.pulledMap Δ A e σ) (subTm x σ) (subTm y σ) (subTm p σ) t
abbrev firstRecoveryAt (_Γ Δ A B e x y p σ t : Expression V) :=
  firstElementRecovery Δ (subTy A σ) (subTy B σ) (FiberPathSubstitution.pulledMap Δ A e σ) (subTm x σ) (subTm y σ) (subTm p σ) t

variable (hB : Ty (Ω := Ω) Γ B) (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p) (hs : Sub (Ω := Ω) Δ Γ σ)
    (hK : SEqual (subTy (FiberPathEncoding.target Γ A B e x y p) σ) (pulledTarget Γ Δ A B e x y p σ))
    (ht : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.target Γ A B e x y p) σ) t)

def decodeAtTyped (hB : Ty (Ω := Ω) Γ B) (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p) (hs : Sub (Ω := Ω) Δ Γ σ)
    (hK : SEqual (subTy (FiberPathEncoding.target Γ A B e x y p) σ) (pulledTarget Γ Δ A B e x y p σ))
    (ht : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.target Γ A B e x y p) σ) t) : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.source Γ A B e x y p) σ) (decodeAt Γ Δ A B e x y p σ t) := by
  exact Reindexing.Tm.convert
    (stableDecodeElement (Reindexing.retain (hx.substitute hs)) (Reindexing.retain (hB.substitute hs))
      (Reindexing.retain (FiberNormalization.pulledMapType hx.family hB he hs)) (Reindexing.retain (hy.substitute hs))
      (Reindexing.retain (FiberPathSubstitution.pathTyped hB he hx hy hp hs)) (Reindexing.Tm.convert ht hK))
    (FiberPathSubstitution.sourceSub hB he hx hy hp hs).symmetric

def firstRecoveryAtTyped (hB : Ty (Ω := Ω) Γ B) (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p) (hs : Sub (Ω := Ω) Δ Γ σ)
    (hK : SEqual (subTy (FiberPathEncoding.target Γ A B e x y p) σ) (pulledTarget Γ Δ A B e x y p σ))
    (ht : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.target Γ A B e x y p) σ) t) : Reindexing.Tm (Ω := Ω) Δ
    (identity (FiberPathEncoding.domainPath (subTy A σ) (subTm x σ) (subTm y σ))
      (FiberPathEncoding.firstAction Δ (subTy A σ) (subTy B σ) (FiberPathSubstitution.pulledMap Δ A e σ)
        (subTm x σ) (subTm y σ) (subTm p σ) (decodeAt Γ Δ A B e x y p σ t))
      (WholePair.elementFirst Δ (subTy A σ) (subTy B σ) (FiberPathSubstitution.pulledMap Δ A e σ)
        (subTm x σ) (subTm y σ) (subTm p σ) t)) (firstRecoveryAt Γ Δ A B e x y p σ t) := by
  exact stableFirstElementRecovery (Reindexing.retain (hx.substitute hs)) (Reindexing.retain (hB.substitute hs))
    (Reindexing.retain (FiberNormalization.pulledMapType hx.family hB he hs)) (Reindexing.retain (hy.substitute hs))
    (Reindexing.retain (FiberPathSubstitution.pathTyped hB he hx hy hp hs)) (Reindexing.Tm.convert ht hK)

abbrev pulledDomain (A x y σ : Expression V) := FiberPathEncoding.domainPath (subTy A σ) (subTm x σ) (subTm y σ)
abbrev pulledBody (Δ A B e x y p σ : Expression V) :=
  FiberPathEncoding.targetBody Δ (subTy A σ) (subTy B σ) (FiberPathSubstitution.pulledMap Δ A e σ) (subTm x σ) (subTm y σ) (subTm p σ)
abbrev actualRecoveryAt (Γ Δ A B e x y p σ t a v : Expression V) :=
  propFiberPath Δ (pulledDomain A x y σ) (pulledBody Δ A B e x y p σ) a t (firstRecoveryAt Γ Δ A B e x y p σ t) v

/-- Actual E application needs only its first-coordinate equation; higher coherence is retained. -/
def actualRecoveryAtTyped (hB : Ty (Ω := Ω) Γ B) (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p) (hs : Sub (Ω := Ω) Δ Γ σ)
    (hK : SEqual (subTy (FiberPathEncoding.target Γ A B e x y p) σ) (pulledTarget Γ Δ A B e x y p σ))
    (ht : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.target Γ A B e x y p) σ) t)
    (ha : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.target Γ A B e x y p) σ) a)
    (hfirst : SEqual (sigmaFirst Δ (pulledDomain A x y σ) (pulledBody Δ A B e x y p σ) a)
      (FiberPathEncoding.firstAction Δ (subTy A σ) (subTy B σ) (FiberPathSubstitution.pulledMap Δ A e σ)
        (subTm x σ) (subTm y σ) (subTm p σ) (decodeAt Γ Δ A B e x y p σ t)))
    (hv : Reindexing.Tm (Ω := Ω) (pairwiseContext (extend Δ (pulledDomain A x y σ)) (pulledBody Δ A B e x y p σ))
      (pairwiseBody (extend Δ (pulledDomain A x y σ)) (pulledBody Δ A B e x y p σ)) v) :
    Reindexing.Tm (Ω := Ω) Δ (identity (subTy (FiberPathEncoding.target Γ A B e x y p) σ) a t)
      (actualRecoveryAt Γ Δ A B e x y p σ t a v) :=
  Reindexing.Tm.convert
    (stablePropFiberPath (Reindexing.retain ((hx.substitute hs).identity (hy.substitute hs)))
      (Reindexing.retain (FiberPathEncoding.targetBodyTyped (hB.substitute hs) (FiberNormalization.pulledMapType hx.family hB he hs)
        (hx.substitute hs) (hy.substitute hs) (FiberPathSubstitution.pathTyped hB he hx hy hp hs)))
      (Reindexing.Tm.convert ha hK) (Reindexing.Tm.convert ht hK)
      (Reindexing.Tm.convert (firstRecoveryAtTyped hB he hx hy hp hs hK ht)
        (sIdentity (.reflexive _) hfirst.symmetric (.reflexive _))) hv)
    (sIdentity hK.symmetric (.reflexive _) (.reflexive _))

abbrev decodeBody (Γ A B e x y p : Expression V) :=
  decodeAt Γ (extend Γ (FiberPathEncoding.target Γ A B e x y p)) A B e x y p
    (weaken Γ (FiberPathEncoding.target Γ A B e x y p)) (generic Γ (FiberPathEncoding.target Γ A B e x y p))
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.Closure
namespace SquareKit.Internal.DependentJudgments.Proposition.StableContractibility
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type}
abbrev liftExpression (t : Sigma.Expression V) : Proposition.Expression V :=
  (((t.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature
abbrev liftJudgment (j : Sigma.Judgment V) : Proposition.Judgment V :=
  (((j.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature

private def liftStable {Ω : List (Sigma.Judgment V)} {j : Sigma.Judgment V}
    (d : Derivation Sigma.Reindexing.theory Ω j) :
    Derivation Proposition.Reindexing.theory (Ω.map liftJudgment) (liftJudgment j) := by
  have dp := Pi.Reindexing.retainStableSigma.transport (d.inl Pi.rule)
  have dt := Truncation.Reindexing.retainStablePi.transport (dp.inl Truncation.rule)
  have dk := PredicateCode.Reindexing.retainStableTruncation.transport (dt.inl PredicateCode.rule)
  have dr := Proposition.Reindexing.retainStablePredicateCode.transport (dk.inl Proposition.rule)
  simpa only [List.map_map,Function.comp_def] using dr

private def liftFamily {Ω : List (Sigma.Judgment V)} {Γ A : Sigma.Expression V}
    (hA : Sigma.Reindexing.Ty (Ω := Ω) Γ A) :
    Derivation Proposition.Reindexing.theory (Ω.map liftJudgment) (Syntax.family (liftExpression Γ) (liftExpression A)) := by
  have d := liftStable hA
  convert d using 1
  change Atom.pred _ _ = Atom.pred _ _
  congr 1
  funext i
  fin_cases i <;> rfl
private def liftTerm {Ω : List (Sigma.Judgment V)} {Γ A x : Sigma.Expression V}
    (hx : Sigma.Reindexing.Tm (Ω := Ω) Γ A x) :
    Derivation Proposition.Reindexing.theory (Ω.map liftJudgment)
      (Syntax.term (liftExpression Γ) (liftExpression A) (liftExpression x)) := by
  have d := liftStable hx
  convert d using 1
  change Atom.pred _ _ = Atom.pred _ _
  congr 1
  funext i
  fin_cases i <;> rfl
private def liftOpen {Ω : List (Sigma.Judgment V)} {Γ A x H : Sigma.Expression V}
    (hH : Sigma.Reindexing.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.pathFamily Γ A x) H) :
    Derivation Proposition.Reindexing.theory (Ω.map liftJudgment)
      (Syntax.term (Syntax.extend (liftExpression Γ) (liftExpression A))
        (Retract.pathFamily (liftExpression Γ) (liftExpression A) (liftExpression x)) (liftExpression H)) := by
  have d := liftStable hH
  convert d using 1
  change Atom.pred _ _ = Atom.pred _ _
  congr 1
  funext i
  fin_cases i <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))

private def package {Ω : List (Proposition.Judgment V)} {Γ A x H : Proposition.Expression V}
    (hA : Derivation Proposition.Reindexing.theory Ω (Syntax.family Γ A))
    (hx : Derivation Proposition.Reindexing.theory Ω (Syntax.term Γ A x))
    (hH : Derivation Proposition.Reindexing.theory Ω (Syntax.term (Syntax.extend Γ A) (Retract.pathFamily Γ A x) H)) :
    Derivation Proposition.Reindexing.theory Ω
      (Syntax.term Γ (Contractibility.isContr Γ A) (Contractibility.ofProposition Γ A x)) := by
  let prem : Fin 3 → Proposition.Judgment V := ![Syntax.family Γ A,Syntax.term Γ A x,
    Syntax.term (Syntax.extend Γ A) (Retract.pathFamily Γ A x) H]
  have hh (i : Fin 3) : Derivation Proposition.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have d := Proposition.Reindexing.retain.transport (Retract.contractible (hh 0) (hh 1) (hh 2))
  apply d.cut
  intro j hj
  have hs : ∀ i : Fin 3, Derivation Proposition.Reindexing.theory Ω (prem i) :=
    Fin.cases hA (Fin.cases hx (Fin.cases hH (fun i => nomatch i)))
  classical
  let i := Classical.choose (List.mem_ofFn.mp hj)
  have hi : prem i = j := Classical.choose_spec (List.mem_ofFn.mp hj)
  exact hi ▸ hs i

/-- A stable-Sigma source contraction packages into the actual retained internal isContr family. -/
def sourceContractible {Ω : List (Sigma.Judgment V)} {Γ A x H : Sigma.Expression V}
    (hA : Sigma.Reindexing.Ty (Ω := Ω) Γ A)
    (hx : Sigma.Reindexing.Tm (Ω := Ω) Γ A x)
    (hH : Sigma.Reindexing.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.pathFamily Γ A x) H) :
    Derivation Proposition.Reindexing.theory (Ω.map liftJudgment)
      (Syntax.term (liftExpression Γ) (Contractibility.isContr (liftExpression Γ) (liftExpression A))
        (Contractibility.ofProposition (liftExpression Γ) (liftExpression A) (liftExpression x))) :=
  package (liftFamily hA) (liftTerm hx) (liftOpen hH)
end SquareKit.Internal.DependentJudgments.Proposition.StableContractibility
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.Closure
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B e x y p c H v : Expression V}
local notation "SEqual" => Reindexing.Equal (Ω := Ω)

variable (hB : Ty (Ω := Ω) Γ B) (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)

abbrev KContext (Γ A B e x y p : Expression V) := extend Γ (FiberPathEncoding.target Γ A B e x y p)
abbrev KWeaken (Γ A B e x y p : Expression V) := weaken Γ (FiberPathEncoding.target Γ A B e x y p)
abbrev KGeneric (Γ A B e x y p : Expression V) := generic Γ (FiberPathEncoding.target Γ A B e x y p)

def decodeBodyTyped : Reindexing.Tm (Ω := Ω) (KContext Γ A B e x y p)
    (subTy (FiberPathEncoding.source Γ A B e x y p) (KWeaken Γ A B e x y p)) (decodeBody Γ A B e x y p) := by
  have hK := FiberPathEncoding.targetTyped hB he hx hy hp
  exact decodeAtTyped hB he hx hy hp hK.weaken (FiberPathClosure.targetSubBaseInputs hK.weaken hB he hx hy hp)
    (Reindexing.retain hK.generic)

abbrev closedComposite (Γ A B e x y p : Expression V) :=
  FiberPathClosure.applyClosed Γ A B e x y p (KWeaken Γ A B e x y p) (decodeBody Γ A B e x y p)
abbrev closedRecovery (Γ A B e x y p v : Expression V) :=
  actualRecoveryAt Γ (KContext Γ A B e x y p) A B e x y p (KWeaken Γ A B e x y p) (KGeneric Γ A B e x y p)
    (closedComposite Γ A B e x y p) v
abbrev closedFirstEquation (Γ A B e x y p : Expression V) : Judgment V := .eq
  (sigmaFirst (KContext Γ A B e x y p) (pulledDomain A x y (KWeaken Γ A B e x y p))
    (pulledBody (KContext Γ A B e x y p) A B e x y p (KWeaken Γ A B e x y p)) (closedComposite Γ A B e x y p))
  (FiberPathEncoding.firstAction (KContext Γ A B e x y p) (subTy A (KWeaken Γ A B e x y p))
    (subTy B (KWeaken Γ A B e x y p)) (FiberPathSubstitution.pulledMap (KContext Γ A B e x y p) A e (KWeaken Γ A B e x y p))
    (subTm x (KWeaken Γ A B e x y p)) (subTm y (KWeaken Γ A B e x y p)) (subTm p (KWeaken Γ A B e x y p))
    (decodeBody Γ A B e x y p))
abbrev uniformSecondWitness (Γ A B e x y p v : Expression V) : Judgment V :=
  term (pairwiseContext (extend (KContext Γ A B e x y p) (pulledDomain A x y (KWeaken Γ A B e x y p)))
    (pulledBody (KContext Γ A B e x y p) A B e x y p (KWeaken Γ A B e x y p)))
    (pairwiseBody (extend (KContext Γ A B e x y p) (pulledDomain A x y (KWeaken Γ A B e x y p)))
      (pulledBody (KContext Γ A B e x y p) A B e x y p (KWeaken Γ A B e x y p))) v

private def closedRecoveryFromFirst
    (hfirst : Derivation Reindexing.theory Ω (closedFirstEquation Γ A B e x y p))
    (hv : Derivation Reindexing.theory Ω (uniformSecondWitness Γ A B e x y p v)) :
    Reindexing.Tm (Ω := Ω) (KContext Γ A B e x y p)
      (identity (subTy (FiberPathEncoding.target Γ A B e x y p) (KWeaken Γ A B e x y p))
        (closedComposite Γ A B e x y p) (KGeneric Γ A B e x y p)) (closedRecovery Γ A B e x y p v) := by
  have hK := FiberPathEncoding.targetTyped hB he hx hy hp
  exact actualRecoveryAtTyped hB he hx hy hp hK.weaken (FiberPathClosure.targetSubBaseInputs hK.weaken hB he hx hy hp)
    (Reindexing.retain hK.generic)
    (FiberPathClosure.applyClosedTyped (Reindexing.retain hB) (Reindexing.retain he) (Reindexing.retain hx)
      (Reindexing.retain hy) (Reindexing.retain hp) (Reindexing.retain hK.weaken) (decodeBodyTyped hB he hx hy hp)) hfirst hv

private def stableRetractCenter {Γ X Y c r : Expression V}
    (hY : Reindexing.Ty (Ω := Ω) Γ Y) (hc : Reindexing.Tm (Ω := Ω) Γ X c)
    (hr : Reindexing.Tm (Ω := Ω) (extend Γ X) (subTy Y (weaken Γ X)) r) :
    Reindexing.Tm (Ω := Ω) Γ Y (Retract.center Γ X c r) := by
  let prem : Fin 3 → Judgment V := ![family Γ Y,term Γ X c,term (extend Γ X) (subTy Y (weaken Γ X)) r]
  have hh (i : Fin 3) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (Reindexing.retain (Retract.centerTyped (hh 0) (hh 1) (hh 2)))
    (Fin.cases hY (Fin.cases hc (Fin.cases hr (fun i => nomatch i))))
private def stableRetractContraction {Γ X Y c H r s R : Expression V}
    (hY : Reindexing.Ty (Ω := Ω) Γ Y) (hc : Reindexing.Tm (Ω := Ω) Γ X c)
    (hH : Reindexing.Tm (Ω := Ω) (extend Γ X) (pathFamily Γ X c) H)
    (hr : Reindexing.Tm (Ω := Ω) (extend Γ X) (subTy Y (weaken Γ X)) r)
    (hs : Reindexing.Tm (Ω := Ω) (extend Γ Y) (subTy X (weaken Γ Y)) s)
    (hR : Reindexing.Tm (Ω := Ω) (extend Γ Y)
      (identity (subTy Y (weaken Γ Y)) (InjectiveFiber.applyAt X r (weaken Γ Y) s) (generic Γ Y)) R) :
    Reindexing.Tm (Ω := Ω) (extend Γ Y) (pathFamily Γ Y (Retract.center Γ X c r)) (Retract.contraction Γ X Y c H r s R) := by
  let prem : Fin 6 → Judgment V := ![family Γ Y,term Γ X c,term (extend Γ X) (pathFamily Γ X c) H,
    term (extend Γ X) (subTy Y (weaken Γ X)) r,term (extend Γ Y) (subTy X (weaken Γ Y)) s,
    term (extend Γ Y) (identity (subTy Y (weaken Γ Y)) (InjectiveFiber.applyAt X r (weaken Γ Y) s) (generic Γ Y)) R]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (Reindexing.retain (Retract.contractionTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5)))
    (Fin.cases hY (Fin.cases hc (Fin.cases hH (Fin.cases hr (Fin.cases hs (Fin.cases hR (fun i => nomatch i)))))))

abbrev center (Γ A B e x y p c : Expression V) :=
  Retract.center Γ (FiberPathEncoding.source Γ A B e x y p) c (FiberPathClosure.closed Γ A B e x y p)
abbrev contraction (Γ A B e x y p c H v : Expression V) :=
  Retract.contraction Γ (FiberPathEncoding.source Γ A B e x y p) (FiberPathEncoding.target Γ A B e x y p) c H
    (FiberPathClosure.closed Γ A B e x y p) (decodeBody Γ A B e x y p) (closedRecovery Γ A B e x y p v)

def centerTyped (hc : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) c) :
    Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) (center Γ A B e x y p c) :=
  stableRetractCenter (Reindexing.retain (FiberPathEncoding.targetTyped hB he hx hy hp)) hc
    (FiberPathClosure.closedTyped (Reindexing.retain hB) (Reindexing.retain he) (Reindexing.retain hx) (Reindexing.retain hy) (Reindexing.retain hp))
private def contractionFromFirst
    (hc : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) c)
    (hH : Reindexing.Tm (Ω := Ω) (extend Γ (FiberPathEncoding.source Γ A B e x y p)) (pathFamily Γ (FiberPathEncoding.source Γ A B e x y p) c) H)
    (hfirst : Derivation Reindexing.theory Ω (closedFirstEquation Γ A B e x y p))
    (hv : Derivation Reindexing.theory Ω (uniformSecondWitness Γ A B e x y p v)) :
    Reindexing.Tm (Ω := Ω) (KContext Γ A B e x y p)
      (pathFamily Γ (FiberPathEncoding.target Γ A B e x y p) (center Γ A B e x y p c)) (contraction Γ A B e x y p c H v) :=
  stableRetractContraction (Reindexing.retain (FiberPathEncoding.targetTyped hB he hx hy hp)) hc hH
    (FiberPathClosure.closedTyped (Reindexing.retain hB) (Reindexing.retain he) (Reindexing.retain hx) (Reindexing.retain hy) (Reindexing.retain hp))
    (decodeBodyTyped hB he hx hy hp) (closedRecoveryFromFirst hB he hx hy hp hfirst hv)

private def contractibleFromFirst
    (hc : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) c)
    (hH : Reindexing.Tm (Ω := Ω) (extend Γ (FiberPathEncoding.source Γ A B e x y p)) (pathFamily Γ (FiberPathEncoding.source Γ A B e x y p) c) H)
    (hfirst : Derivation Reindexing.theory Ω (closedFirstEquation Γ A B e x y p))
    (hv : Derivation Reindexing.theory Ω (uniformSecondWitness Γ A B e x y p v)) :
    Derivation Proposition.Reindexing.theory (Ω.map Proposition.StableContractibility.liftJudgment)
      (Proposition.Syntax.term (Proposition.StableContractibility.liftExpression Γ)
        (Proposition.Contractibility.isContr (Proposition.StableContractibility.liftExpression Γ)
          (Proposition.StableContractibility.liftExpression (FiberPathEncoding.target Γ A B e x y p)))
        (Proposition.Contractibility.ofProposition (Proposition.StableContractibility.liftExpression Γ)
          (Proposition.StableContractibility.liftExpression (FiberPathEncoding.target Γ A B e x y p))
          (Proposition.StableContractibility.liftExpression (center Γ A B e x y p c)))) :=
  Proposition.StableContractibility.sourceContractible (Reindexing.retain (FiberPathEncoding.targetTyped hB he hx hy hp))
    (centerTyped hB he hx hy hp hc) (contractionFromFirst hB he hx hy hp hc hH hfirst hv)
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.Closure
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.Closure
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A B e x y p c H v : Expression V}
variable (hB : Ty (Ω := Ω) Γ B) (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)

private def closedFirstDerived : Derivation Reindexing.theory Ω (closedFirstEquation Γ A B e x y p) :=
  FiberPathClosure.applyClosedFirst (Reindexing.retain hB) (Reindexing.retain he) (Reindexing.retain hx)
    (Reindexing.retain hy) (Reindexing.retain hp) (Reindexing.retain (FiberPathEncoding.targetTyped hB he hx hy hp).weaken)
    (decodeBodyTyped hB he hx hy hp)

def closedRecoveryTyped
    (hv : Derivation Reindexing.theory Ω (uniformSecondWitness Γ A B e x y p v)) :
    Reindexing.Tm (Ω := Ω) (KContext Γ A B e x y p)
      (identity (subTy (FiberPathEncoding.target Γ A B e x y p) (KWeaken Γ A B e x y p))
        (closedComposite Γ A B e x y p) (KGeneric Γ A B e x y p)) (closedRecovery Γ A B e x y p v) :=
  closedRecoveryFromFirst hB he hx hy hp (closedFirstDerived hB he hx hy hp) hv

def contractionTyped
    (hc : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) c)
    (hH : Reindexing.Tm (Ω := Ω) (extend Γ (FiberPathEncoding.source Γ A B e x y p)) (pathFamily Γ (FiberPathEncoding.source Γ A B e x y p) c) H)
    (hv : Derivation Reindexing.theory Ω (uniformSecondWitness Γ A B e x y p v)) :
    Reindexing.Tm (Ω := Ω) (KContext Γ A B e x y p)
      (pathFamily Γ (FiberPathEncoding.target Γ A B e x y p) (center Γ A B e x y p c)) (contraction Γ A B e x y p c H v) :=
  contractionFromFirst hB he hx hy hp hc hH (closedFirstDerived hB he hx hy hp) hv

def contractibleTyped
    (hc : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) c)
    (hH : Reindexing.Tm (Ω := Ω) (extend Γ (FiberPathEncoding.source Γ A B e x y p)) (pathFamily Γ (FiberPathEncoding.source Γ A B e x y p) c) H)
    (hv : Derivation Reindexing.theory Ω (uniformSecondWitness Γ A B e x y p v)) :
    Derivation Proposition.Reindexing.theory (Ω.map Proposition.StableContractibility.liftJudgment)
      (Proposition.Syntax.term (Proposition.StableContractibility.liftExpression Γ)
        (Proposition.Contractibility.isContr (Proposition.StableContractibility.liftExpression Γ)
          (Proposition.StableContractibility.liftExpression (FiberPathEncoding.target Γ A B e x y p)))
        (Proposition.Contractibility.ofProposition (Proposition.StableContractibility.liftExpression Γ)
          (Proposition.StableContractibility.liftExpression (FiberPathEncoding.target Γ A B e x y p))
          (Proposition.StableContractibility.liftExpression (center Γ A B e x y p c)))) :=
  contractibleFromFirst hB he hx hy hp hc hH (closedFirstDerived hB he hx hy hp) hv

abbrev closedPremises : Fin 8 → Judgment (Fin 10) := ![
  family (.var 0) (.var 2),term (extend (.var 0) (.var 1)) (subTy (.var 2) (weaken (.var 0) (.var 1))) (.var 3),
  term (.var 0) (.var 1) (.var 4),term (.var 0) (.var 1) (.var 5),
  term (.var 0) (FiberPathEncoding.imagePath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6),
  term (.var 0) (FiberPathEncoding.source (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) (.var 7),
  term (extend (.var 0) (FiberPathEncoding.source (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)))
    (pathFamily (.var 0) (FiberPathEncoding.source (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) (.var 7)) (.var 8),
  uniformSecondWitness (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 9)]
abbrev closedK : Expression (Fin 10) := FiberPathEncoding.target (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
abbrev closedCenter : Expression (Fin 10) := center (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
abbrev closedH : Expression (Fin 10) := contraction (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
abbrev closedContractionRule : Rule Sigma.signature := {
  parameterCount := 10, hypotheses := 8, premise := closedPremises,
  conclusion := term (extend (.var 0) closedK) (pathFamily (.var 0) closedK closedCenter) closedH }
abbrev closedCenterRule : Rule Sigma.signature := {
  parameterCount := 10, hypotheses := 8, premise := closedPremises,
  conclusion := term (.var 0) closedK closedCenter }
private def closedHypothesis (i : Fin 8) : Derivation Sigma.theory (List.ofFn closedPremises) (closedPremises i) :=
  .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
def closedContractionDerivation : Derivation Reindexing.theory (List.ofFn closedContractionRule.premise) closedContractionRule.conclusion :=
  contractionTyped (closedHypothesis 0) (closedHypothesis 1) (closedHypothesis 2) (closedHypothesis 3) (closedHypothesis 4)
    (Reindexing.retain (closedHypothesis 5)) (Reindexing.retain (closedHypothesis 6)) (Reindexing.retain (closedHypothesis 7))
def closedCenterDerivation : Derivation Reindexing.theory (List.ofFn closedCenterRule.premise) closedCenterRule.conclusion :=
  centerTyped (closedHypothesis 0) (closedHypothesis 1) (closedHypothesis 2) (closedHypothesis 3) (closedHypothesis 4)
    (Reindexing.retain (closedHypothesis 5))

abbrev closedContractibilityRule : Rule Proposition.signature := {
  parameterCount := 10, hypotheses := 8,
  premise := fun i => Proposition.StableContractibility.liftJudgment (closedPremises i),
  conclusion := Proposition.Syntax.term (.var 0)
    (Proposition.Contractibility.isContr (.var 0) (Proposition.StableContractibility.liftExpression closedK))
    (Proposition.Contractibility.ofProposition (.var 0) (Proposition.StableContractibility.liftExpression closedK)
      (Proposition.StableContractibility.liftExpression closedCenter)) }
def closedContractibilityDerivation : Derivation Proposition.Reindexing.theory
    (List.ofFn closedContractibilityRule.premise) closedContractibilityRule.conclusion := by
  have hK := FiberPathEncoding.targetTyped (closedHypothesis 0) (closedHypothesis 1) (closedHypothesis 2) (closedHypothesis 3) (closedHypothesis 4)
  have d := Proposition.StableContractibility.sourceContractible (Reindexing.retain hK) closedCenterDerivation closedContractionDerivation
  have liftVar (i : Fin 10) : Proposition.StableContractibility.liftExpression (Term.var i) = (Term.var i : Proposition.Expression (Fin 10)) := rfl
  simpa only [List.map_ofFn, Function.comp_def, closedK, liftVar] using d
end SquareKit.Internal.DependentJudgments.Sigma.FiberPathDecoding.Closure
