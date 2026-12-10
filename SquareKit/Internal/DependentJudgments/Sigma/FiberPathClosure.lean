import SquareKit.Internal.DependentJudgments.Sigma.FiberPathSubstitution

/-! The closed path-fiber encoder and its actual application equation. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.FiberPathClosure
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A B Q T t e x y p σ : Expression V}

private def recipe {W : Type} (t : Expression W) (a b : W → Expression V)
    (h : ∀ w, Equal (Ω := Ω) (a w) (b w)) : Equal (Ω := Ω) (t.subst a) (t.subst b) := by
  induction t with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih

private def liftCongr {g a σ τ : Expression V} (h : Equal (Ω := Ω) σ τ) :
    Equal (Ω := Ω) (Sigma.lift g a σ) (Sigma.lift g a τ) := by
  have out := recipe (Sigma.lift (.var 0) (.var 1) (.var 2) : Expression (Fin 3)) ![g,a,σ] ![g,a,τ]
    (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases h (fun i => nomatch i))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

variable (hQ : Ty (Ω := Ω) Γ Q) (hσ : Sub (Ω := Ω) Δ Γ σ)

def liftOver : Equal (Ω := Ω) (comp (weaken Γ Q) (Sigma.lift Δ Q σ)) (comp σ (weaken Δ (subTy Q σ))) :=
  hQ.weakenPair (hσ.comp (hQ.substitute hσ).weaken) ((hQ.substitute hσ).generic.convert (hQ.subComp hσ (hQ.substitute hσ).weaken))

def liftType (hT : Ty (Ω := Ω) Γ T) : Equal (Ω := Ω)
    (subTy (subTy T (weaken Γ Q)) (Sigma.lift Δ Q σ)) (subTy (subTy T σ) (weaken Δ (subTy Q σ))) :=
  (hT.subComp hQ.weaken (InjectiveFiber.liftSub hQ hσ)).transitive
    ((Equal.subTy (.reflexive _) (liftOver hQ hσ)).transitive (hT.subComp hσ (hQ.substitute hσ).weaken).symmetric)

def liftTerm (ht : Tm (Ω := Ω) Γ T t) : Equal (Ω := Ω)
    (subTm (subTm t (weaken Γ Q)) (Sigma.lift Δ Q σ)) (subTm (subTm t σ) (weaken Δ (subTy Q σ))) :=
  (ht.subComp hQ.weaken (InjectiveFiber.liftSub hQ hσ)).transitive
    ((Equal.subTm (.reflexive _) (liftOver hQ hσ)).transitive (ht.subComp hσ (hQ.substitute hσ).weaken).symmetric)

def liftVariable : Equal (Ω := Ω) (subTm (generic Γ Q) (Sigma.lift Δ Q σ)) (generic Δ (subTy Q σ)) :=
  hQ.variablePair (hσ.comp (hQ.substitute hσ).weaken) ((hQ.substitute hσ).generic.convert (hQ.subComp hσ (hQ.substitute hσ).weaken))

def liftFunction (hA : Ty (Ω := Ω) Γ A)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e) : Equal (Ω := Ω)
    (subTm (subTm e (Sigma.lift (extend Γ Q) A (weaken Γ Q)))
      (Sigma.lift (extend Δ (subTy Q σ)) (subTy A (weaken Γ Q)) (Sigma.lift Δ Q σ)))
    (subTm (subTm e (Sigma.lift Δ A σ)) (Sigma.lift (extend Δ (subTy Q σ)) (subTy A σ) (weaken Δ (subTy Q σ)))) := by
  have hl := InjectiveFiber.liftSub hA hQ.weaken
  have hl' := InjectiveFiber.liftSub (hA.substitute hQ.weaken) (InjectiveFiber.liftSub hQ hσ)
  have hr := InjectiveFiber.liftSub hA hσ
  have hr' := InjectiveFiber.liftSub (hA.substitute hσ) (hQ.substitute hσ).weaken
  have maps := (PathMapComparison.liftComp hQ.weaken (InjectiveFiber.liftSub hQ hσ) hA).transitive
    ((liftCongr (liftOver hQ hσ)).transitive (PathMapComparison.liftComp hσ (hQ.substitute hσ).weaken hA).symmetric)
  exact (he.subComp hl hl').transitive ((Equal.subTm (.reflexive _) maps).transitive (he.subComp hr hr').symmetric)

abbrev actionOver (g a b e x y q : Expression V) :=
  ordinaryAp (extend g q) (subTy a (weaken g q)) (subTy b (weaken g q))
    (subTm x (weaken g q)) (subTm y (weaken g q)) (generic g q) (subTm e (Sigma.lift (extend g q) a (weaken g q)))
abbrev bodyOver (g a b e x y p q : Expression V) :=
  identity (subTy (FiberPathEncoding.imagePath g a b e x y) (weaken g q))
    (actionOver g a b e x y q) (subTm p (weaken g q))

variable (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)

/-- Source reindexing of the chosen generic ordinary action before normalizing Q. -/
def actionSub : Equal (Ω := Ω)
    (subTm (FiberPathEncoding.actionBody Γ A B e x y) (Sigma.lift Δ (identity A x y) σ))
    (actionOver Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTy (identity A x y) σ)) := by
  have hP := hx.identity hy
  have hw := hP.weaken
  have hl := InjectiveFiber.liftSub hP hσ
  have hq := hP.generic.convert (hx.identitySub hy hw)
  have out := PathMapComparison.ordinaryApSub (hB.substitute hw)
    (FiberNormalization.pulledMapType hx.family hB he hw) (hx.substitute hw) hl (hy.substitute hw) hq
  exact out.transitive (PathMapComparison.apCongr (.reflexive _) (liftType hP hσ hx.family) (liftType hP hσ hB)
    (liftTerm hP hσ hx) (liftTerm hP hσ hy) (liftVariable hP hσ) (liftFunction hP hσ hx.family he))

/-- Original-map applications are compared by source substitution laws. -/
def imagePathSub : Equal (Ω := Ω) (subTy (FiberPathEncoding.imagePath Γ A B e x y) σ)
    (FiberPathEncoding.imagePath Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ)) :=
  ((FiberPathEncoding.imageTyped hB he hx).identitySub (FiberPathEncoding.imageTyped hB he hy) hσ).transitive
    (Equal.identity (.reflexive _) (FiberPathSubstitution.imageSub he hσ hx) (FiberPathSubstitution.imageSub he hσ hy))

private def bodyOverCongr {g a b e x y p q q' : Expression V} (hq : Equal (Ω := Ω) q q') :
    Equal (Ω := Ω) (bodyOver g a b e x y p q) (bodyOver g a b e x y p q') := by
  have hw : Equal (Ω := Ω) (weaken g q) (weaken g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .weaken))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hg : Equal (Ω := Ω) (extend g q) (extend g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .extend))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hv : Equal (Ω := Ω) (generic g q) (generic g q') :=
    Derivation.congruence (T := Sigma.theory) (.inl (.inl .generic))
      (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hl := recipe (Sigma.lift (.var 0) (.var 1) (.var 2) : Expression (Fin 3))
    ![extend g q,a,weaken g q] ![extend g q',a,weaken g q']
    (Fin.cases hg (Fin.cases (.reflexive _) (Fin.cases hw (fun i => nomatch i))))
  have hl' : Equal (Ω := Ω) (Sigma.lift (extend g q) a (weaken g q)) (Sigma.lift (extend g q') a (weaken g q')) := by
    convert hl using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  have ha := PathMapComparison.apCongr hg (Equal.subTy (.reflexive a) hw) (Equal.subTy (.reflexive b) hw)
    (Equal.subTm (.reflexive x) hw) (Equal.subTm (.reflexive y) hw) hv (Equal.subTm (.reflexive e) hl')
  exact Equal.identity (Equal.subTy (.reflexive _) hw) ha (Equal.subTm (.reflexive _) hw)

def bodySub : Equal (Ω := Ω)
    (subTy (FiberPathEncoding.targetBody Γ A B e x y p) (Sigma.lift Δ (identity A x y) σ))
    (FiberPathEncoding.targetBody Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ)) := by
  have hP := hx.identity hy
  have hb := (FiberPathEncoding.actionBodyTyped hB he hx hy).identitySub (hp.substitute hP.weaken) (InjectiveFiber.liftSub hP hσ)
  have htype := (liftType hP hσ hp.family).transitive (Equal.subTy (imagePathSub hσ hB he hx hy) (.reflexive _))
  have out : Equal (Ω := Ω)
      (subTy (FiberPathEncoding.targetBody Γ A B e x y p) (Sigma.lift Δ (identity A x y) σ))
      (bodyOver Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ) (subTy (identity A x y) σ)) :=
    hb.transitive (Equal.identity htype (actionSub hσ hB he hx hy) (liftTerm hP hσ hp))
  exact out.transitive (bodyOverCongr (hx.identitySub hy hσ))

/-- Reindexing K uses precisely the already-admitted stable Sigma formation law. -/
def targetSubBaseInputs : Reindexing.Equal (Ω := Ω) (subTy (FiberPathEncoding.target Γ A B e x y p) σ)
    (FiberPathEncoding.target Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ)) := by
  have hs := Reindexing.Ty.sigmaSub (Reindexing.retain (hx.identity hy)) (Reindexing.retain (FiberPathEncoding.targetBodyTyped hB he hx hy hp)) (Reindexing.retain hσ)
  apply hs.transitive
  exact Derivation.congruence (T := Reindexing.theory) (.inr .sigma)
    (Fin.cases (Reindexing.retain (hx.identitySub hy hσ)) (Fin.cases (Reindexing.retain (bodySub hσ hB he hx hy hp)) (fun i => nomatch i)))


private def cutStable {n : Nat} (prem : Fin n → Judgment V) {out : Judgment V}
    (d : Derivation Reindexing.theory (List.ofFn prem) out)
    (hs : ∀ i, Derivation Reindexing.theory Ω (prem i)) : Derivation Reindexing.theory Ω out :=
  d.cut (by
    classical
    intro p hp
    let i := Classical.choose (List.mem_ofFn.mp hp)
    have hi : prem i = p := Classical.choose_spec (List.mem_ofFn.mp hp)
    exact hi ▸ hs i)
private def cutBase {n : Nat} (prem : Fin n → Judgment V) {out : Judgment V}
    (d : Derivation Sigma.theory (List.ofFn prem) out)
    (hs : ∀ i, Derivation Reindexing.theory Ω (prem i)) : Derivation Reindexing.theory Ω out :=
  cutStable prem (Reindexing.retain d) hs

abbrev dataPremises (Γ A B e x y p : Expression V) : Fin 5 → Judgment V :=
  ![family Γ B, term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A x, term Γ A y, term Γ (FiberPathEncoding.imagePath Γ A B e x y) p]
abbrev reindexPremises (Γ Δ A B e x y p σ : Expression V) : Fin 6 → Judgment V :=
  ![family Γ B, term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A x, term Γ A y, term Γ (FiberPathEncoding.imagePath Γ A B e x y) p, substitution Δ Γ σ]

section StableFacade
variable (hB : Reindexing.Ty (Ω := Ω) Γ B)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ)

def targetSub : Reindexing.Equal (Ω := Ω) (subTy (FiberPathEncoding.target Γ A B e x y p) σ)
    (FiberPathEncoding.target Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ)) := by
  let prem := reindexPremises Γ Δ A B e x y p σ
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (targetSubBaseInputs (hh 5) (hh 0) (hh 1) (hh 2) (hh 3) (hh 4))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hσ (fun i => nomatch i)))))))

def sourceSub : Reindexing.Equal (Ω := Ω) (subTy (FiberPathEncoding.source Γ A B e x y p) σ)
    (FiberPathEncoding.source Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ)) := by
  let prem := reindexPremises Γ Δ A B e x y p σ
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (FiberPathSubstitution.sourceSub (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hσ (fun i => nomatch i)))))))

def sourceType : Reindexing.Ty (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) := by
  let prem := dataPremises Γ A B e x y p
  have hh (i : Fin 5) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem ((FiberPathEncoding.leftTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4)).identity (FiberPathEncoding.rightTyped (hh 0) (hh 1) (hh 2) (hh 3)))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (fun i => nomatch i))))))

def targetType : Reindexing.Ty (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) := by
  let prem := dataPremises Γ A B e x y p
  have hh (i : Fin 5) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (FiberPathEncoding.targetTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (fun i => nomatch i))))))

def encodeTyped {s : Expression V} (hs : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) s) :
    Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.target Γ A B e x y p) (FiberPathEncoding.encode Γ A B e x y p s) := by
  let prem : Fin 6 → Judgment V := ![family Γ B, term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A x, term Γ A y, term Γ (FiberPathEncoding.imagePath Γ A B e x y) p, term Γ (FiberPathEncoding.source Γ A B e x y p) s]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (FiberPathEncoding.encodeTyped (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hs (fun i => nomatch i)))))))
end StableFacade

/-- The actual E body, obtained by weakening the original data and using the generic P-path. -/
abbrev closed (Γ A B e x y p : Expression V) :=
  let P := FiberPathEncoding.source Γ A B e x y p
  let w := weaken Γ P
  FiberPathEncoding.encode (extend Γ P) (subTy A w) (subTy B w)
    (subTm e (Sigma.lift (extend Γ P) A w)) (subTm x w) (subTm y w) (subTm p w) (generic Γ P)

def closedTypedBaseInputs : Reindexing.Tm (Ω := Ω) (extend Γ (FiberPathEncoding.source Γ A B e x y p))
    (subTy (FiberPathEncoding.target Γ A B e x y p) (weaken Γ (FiberPathEncoding.source Γ A B e x y p))) (closed Γ A B e x y p) := by
  have hP := (FiberPathEncoding.leftTyped hB he hx hy hp).identity (FiberPathEncoding.rightTyped hB he hx hy)
  have hw := hP.weaken
  have hg := Reindexing.Tm.convert (Reindexing.retain hP.generic) (FiberPathSubstitution.sourceSub hB he hx hy hp hw)
  have out := encodeTyped (Reindexing.retain (hB.substitute hw))
    (Reindexing.retain (FiberNormalization.pulledMapType hx.family hB he hw))
    (Reindexing.retain (hx.substitute hw)) (Reindexing.retain (hy.substitute hw))
    (Reindexing.retain (FiberPathSubstitution.pathTyped hB he hx hy hp hw)) hg
  exact out.convert (targetSubBaseInputs hw hB he hx hy hp).symmetric

section StableClosure
variable (hB : Reindexing.Ty (Ω := Ω) Γ B)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)

def closedTyped : Reindexing.Tm (Ω := Ω) (extend Γ (FiberPathEncoding.source Γ A B e x y p))
    (subTy (FiberPathEncoding.target Γ A B e x y p) (weaken Γ (FiberPathEncoding.source Γ A B e x y p))) (closed Γ A B e x y p) := by
  let prem := dataPremises Γ A B e x y p
  have hh (i : Fin 5) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (closedTypedBaseInputs (hh 0) (hh 1) (hh 2) (hh 3) (hh 4))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (fun i => nomatch i))))))

abbrev applyClosed (Γ A B e x y p σ s : Expression V) :=
  subTm (closed Γ A B e x y p) (pairSub (FiberPathEncoding.source Γ A B e x y p) σ s)

private def weakenPair {P s : Expression V} (hP : Reindexing.Ty (Ω := Ω) Γ P)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ) (hs : Reindexing.Tm (Ω := Ω) Δ (subTy P σ) s) :
    Reindexing.Equal (Ω := Ω) (comp (weaken Γ P) (pairSub P σ s)) σ := by
  let prem : Fin 3 → Judgment V := ![family Γ P, substitution Δ Γ σ, term Δ (subTy P σ) s]
  have hh (i : Fin 3) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (Sigma.Ty.weakenPair (hh 0) (hh 1) (hh 2)) (Fin.cases hP (Fin.cases hσ (Fin.cases hs (fun i => nomatch i))))

/-- Actual application of the closed E body lands in K pulled along the supplied substitution. -/
def applyClosedTyped {s : Expression V} (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ)
    (hs : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.source Γ A B e x y p) σ) s) :
    Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.target Γ A B e x y p) σ) (applyClosed Γ A B e x y p σ s) := by
  have hP := sourceType hB he hx hy hp
  have hK := targetType hB he hx hy hp
  have hb := Reindexing.Sub.pair hP hσ hs
  have eq : Reindexing.Equal (Ω := Ω)
      (subTy (subTy (FiberPathEncoding.target Γ A B e x y p) (weaken Γ (FiberPathEncoding.source Γ A B e x y p))) (pairSub (FiberPathEncoding.source Γ A B e x y p) σ s))
      (subTy (FiberPathEncoding.target Γ A B e x y p) σ) :=
    (Reindexing.Ty.subComp hK (Reindexing.Ty.weaken hP) hb).transitive
      (Derivation.congruence (T := Reindexing.theory) (.inl (.inl .subTy))
        (Fin.cases (.reflexive _) (Fin.cases (weakenPair hP hσ hs) (fun i => nomatch i))))
  exact Reindexing.Tm.convert (Reindexing.Tm.substitute (closedTyped hB he hx hy hp) hb) eq

end StableClosure


private def sRecipe {W : Type} (t : Expression W) (a b : W → Expression V)
    (h : ∀ w, Reindexing.Equal (Ω := Ω) (a w) (b w)) : Reindexing.Equal (Ω := Ω) (t.subst a) (t.subst b) := by
  induction t with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih

private def sAp {g g' a a' c c' u u' v v' q q' f f' : Expression V}
    (hg : Reindexing.Equal (Ω := Ω) g g') (ha : Reindexing.Equal (Ω := Ω) a a') (hc : Reindexing.Equal (Ω := Ω) c c')
    (hu : Reindexing.Equal (Ω := Ω) u u') (hv : Reindexing.Equal (Ω := Ω) v v') (hq : Reindexing.Equal (Ω := Ω) q q') (hf : Reindexing.Equal (Ω := Ω) f f') :
    Reindexing.Equal (Ω := Ω) (ordinaryAp g a c u v q f) (ordinaryAp g' a' c' u' v' q' f') := by
  let prem : Fin 7 → Judgment V := ![.eq g g',.eq a a',.eq c c',.eq u u',.eq v v',.eq q q',.eq f f']
  have hh (i : Fin 7) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (PathMapComparison.apCongr (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5) (hh 6))
    (Fin.cases hg (Fin.cases ha (Fin.cases hc (Fin.cases hu (Fin.cases hv (Fin.cases hq (Fin.cases hf (fun i => nomatch i))))))))

private def sFirstBody {g a a' f f' : Expression V} (ha : Reindexing.Equal (Ω := Ω) a a') (hf : Reindexing.Equal (Ω := Ω) f f') :
    Reindexing.Equal (Ω := Ω) (FiberSquare.firstBody g a f) (FiberSquare.firstBody g a' f') := by
  have out := sRecipe (FiberSquare.firstBody (.var 0) (.var 1) (.var 2) : Expression (Fin 3)) ![g,a,f] ![g,a',f']
    (Fin.cases (.reflexive _) (Fin.cases ha (Fin.cases hf (fun i => nomatch i))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

private def sApply {g a a' z z' f f' : Expression V} (ha : Reindexing.Equal (Ω := Ω) a a')
    (hz : Reindexing.Equal (Ω := Ω) z z') (hf : Reindexing.Equal (Ω := Ω) f f') :
    Reindexing.Equal (Ω := Ω) (ordinaryApply g a z f) (ordinaryApply g a' z' f') :=
  Reindexing.Equal.subTm hf (Derivation.congruence (T := Reindexing.theory) (.inl (.inl .pair))
    (Fin.cases ha (Fin.cases (.reflexive _) (Fin.cases hz (fun i => nomatch i)))))

private def firstBodyAtStable {F z : Expression V}
    (hA : Reindexing.Ty (Ω := Ω) Γ A) (hF : Reindexing.Ty (Ω := Ω) (extend Γ A) F)
    (hz : Reindexing.Tm (Ω := Ω) Γ (sigma A F) z) : Reindexing.Equal (Ω := Ω)
      (ordinaryApply Γ (sigma A F) z (FiberSquare.firstBody Γ A F)) (sigmaFirst Γ A F z) := by
  let prem : Fin 3 → Judgment V := ![family Γ A,family (extend Γ A) F,term Γ (sigma A F) z]
  have hh (i : Fin 3) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (FiberSquare.firstBodyAt (hh 0) (hh 1) (hh 2)) (Fin.cases hA (Fin.cases hF (Fin.cases hz (fun i => nomatch i))))

private def sigmaFirstSubBaseInputs {F z : Expression V}
    (hA : Ty (Ω := Ω) Γ A) (hF : Ty (Ω := Ω) (extend Γ A) F) (hz : Tm (Ω := Ω) Γ (sigma A F) z)
    (hσ : Sub (Ω := Ω) Δ Γ σ) : Reindexing.Equal (Ω := Ω)
    (subTm (sigmaFirst Γ A F z) σ) (sigmaFirst Δ (subTy A σ) (subTy F (Sigma.lift Δ A σ)) (subTm z σ)) := by
  have hAF := Reindexing.Ty.sigmaSub (Reindexing.retain hA) (Reindexing.retain hF) (Reindexing.retain hσ)
  have h1 := Reindexing.Equal.subTm (Reindexing.retain (FiberSquare.firstBodyAt hA hF hz).symmetric) (.reflexive σ)
  have h2 := Reindexing.retain (FiberPathSubstitution.imageSub (FiberSquare.firstBodyTyped hA hF) hσ hz)
  have h3 := sApply (g := Δ) hAF (.reflexive (subTm z σ)) (MapReindexing.firstBodySub hA hF hσ)
  have hz' := Reindexing.Tm.convert (Reindexing.retain (hz.substitute hσ)) hAF
  exact h1.transitive (h2.transitive (h3.transitive
    (firstBodyAtStable (Reindexing.retain (hA.substitute hσ)) (Reindexing.retain (hF.substitute (InjectiveFiber.liftSub hA hσ))) hz')))

def sigmaFirstSub {F z : Expression V}
    (hA : Reindexing.Ty (Ω := Ω) Γ A) (hF : Reindexing.Ty (Ω := Ω) (extend Γ A) F) (hz : Reindexing.Tm (Ω := Ω) Γ (sigma A F) z)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ) : Reindexing.Equal (Ω := Ω)
    (subTm (sigmaFirst Γ A F z) σ) (sigmaFirst Δ (subTy A σ) (subTy F (Sigma.lift Δ A σ)) (subTm z σ)) := by
  let prem : Fin 4 → Judgment V := ![family Γ A,family (extend Γ A) F,term Γ (sigma A F) z,substitution Δ Γ σ]
  have hh (i : Fin 4) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (sigmaFirstSubBaseInputs (hh 0) (hh 1) (hh 2) (hh 3)) (Fin.cases hA (Fin.cases hF (Fin.cases hz (Fin.cases hσ (fun i => nomatch i)))))

private def firstActionSubBaseInputs {s : Expression V} (hs : Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) s) :
    Reindexing.Equal (Ω := Ω) (subTm (FiberPathEncoding.firstAction Γ A B e x y p s) σ)
      (FiberPathEncoding.firstAction Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ))
        (subTm x σ) (subTm y σ) (subTm p σ) (subTm s σ)) := by
  have hF := FiberPathEncoding.bodyTyped hB he hx hy
  have hu := FiberPathEncoding.leftTyped hB he hx hy hp
  have hv := FiberPathEncoding.rightTyped hB he hx hy
  have ha := PathMapComparison.ordinaryApSub hx.family (FiberSquare.firstBodyTyped hx.family hF) hu hσ hv hs
  have hb := (MapReindexing.firstBodySub hx.family hF hσ).transitive
    (sFirstBody (.reflexive _) (Reindexing.retain (FiberPathSubstitution.bodySub hB he hx hy hσ)))
  exact (Reindexing.retain ha).transitive (sAp (.reflexive _)
    (FiberPathSubstitution.fiberSub hB he hx hy hσ) (.reflexive _)
    (FiberPathSubstitution.leftSub hB he hx hy hp hσ) (FiberPathSubstitution.rightSub hB he hx hy hσ) (.reflexive _) hb)

def firstActionSub {s : Expression V} (hB : Reindexing.Ty (Ω := Ω) Γ B)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hs : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) s)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ) :
    Reindexing.Equal (Ω := Ω) (subTm (FiberPathEncoding.firstAction Γ A B e x y p s) σ)
      (FiberPathEncoding.firstAction Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ))
        (subTm x σ) (subTm y σ) (subTm p σ) (subTm s σ)) := by
  let prem : Fin 7 → Judgment V := ![family Γ B,term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A x,term Γ A y,term Γ (FiberPathEncoding.imagePath Γ A B e x y) p,term Γ (FiberPathEncoding.source Γ A B e x y p) s,substitution Δ Γ σ]
  have hh (i : Fin 7) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (firstActionSubBaseInputs (hh 6) (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hs (Fin.cases hσ (fun i => nomatch i))))))))


private def sId {a a' x x' y y' : Expression V} (ha : Reindexing.Equal (Ω := Ω) a a')
    (hx : Reindexing.Equal (Ω := Ω) x x') (hy : Reindexing.Equal (Ω := Ω) y y') :
    Reindexing.Equal (Ω := Ω) (identity a x y) (identity a' x' y') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inr .identity)) (Fin.cases ha (Fin.cases hx (Fin.cases hy (fun i => nomatch i))))
private def sSubTy {a a' σ σ' : Expression V} (ha : Reindexing.Equal (Ω := Ω) a a') (hσ : Reindexing.Equal (Ω := Ω) σ σ') :
    Reindexing.Equal (Ω := Ω) (subTy a σ) (subTy a' σ') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inl .subTy)) (Fin.cases ha (Fin.cases hσ (fun i => nomatch i)))
private def sSigma {a a' b b' : Expression V} (ha : Reindexing.Equal (Ω := Ω) a a') (hb : Reindexing.Equal (Ω := Ω) b b') :
    Reindexing.Equal (Ω := Ω) (sigma a b) (sigma a' b') :=
  Derivation.congruence (T := Reindexing.theory) (.inr .sigma) (Fin.cases ha (Fin.cases hb (fun i => nomatch i)))
private def sRefl {a a' x x' : Expression V} (ha : Reindexing.Equal (Ω := Ω) a a') (hx : Reindexing.Equal (Ω := Ω) x x') :
    Reindexing.Equal (Ω := Ω) (reflexivity a x) (reflexivity a' x') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inr .reflexivity)) (Fin.cases ha (Fin.cases hx (fun i => nomatch i)))
private def sPair {g a a' b b' x x' y y' : Expression V}
    (ha : Reindexing.Equal (Ω := Ω) a a') (hb : Reindexing.Equal (Ω := Ω) b b')
    (hx : Reindexing.Equal (Ω := Ω) x x') (hy : Reindexing.Equal (Ω := Ω) y y') :
    Reindexing.Equal (Ω := Ω) (Sigma.pair g a b x y) (Sigma.pair g a' b' x' y') := by
  have out := sRecipe (Sigma.pair (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) : Expression (Fin 5))
    ![g,a,b,x,y] ![g,a',b',x',y'] (Fin.cases (.reflexive _) (Fin.cases ha (Fin.cases hb (Fin.cases hx (Fin.cases hy (fun i => nomatch i))))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
private def sFirst {g a a' b b' z z' : Expression V}
    (ha : Reindexing.Equal (Ω := Ω) a a') (hb : Reindexing.Equal (Ω := Ω) b b') (hz : Reindexing.Equal (Ω := Ω) z z') :
    Reindexing.Equal (Ω := Ω) (sigmaFirst g a b z) (sigmaFirst g a' b' z') := by
  have out := sRecipe (sigmaFirst (.var 0) (.var 1) (.var 2) (.var 3) : Expression (Fin 4))
    ![g,a,b,z] ![g,a',b',z'] (Fin.cases (.reflexive _) (Fin.cases ha (Fin.cases hb (Fin.cases hz (fun i => nomatch i)))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

private def sBody {g a a' b b' e e' y y' : Expression V}
    (ha : Reindexing.Equal (Ω := Ω) a a') (hb : Reindexing.Equal (Ω := Ω) b b')
    (he : Reindexing.Equal (Ω := Ω) e e') (hy : Reindexing.Equal (Ω := Ω) y y') :
    Reindexing.Equal (Ω := Ω) (FiberPathEncoding.body g a b e y) (FiberPathEncoding.body g a' b' e' y') := by
  have out := sRecipe (FiberPathEncoding.body (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) : Expression (Fin 5))
    ![g,a,b,e,y] ![g,a',b',e',y'] (Fin.cases (.reflexive _) (Fin.cases ha (Fin.cases hb (Fin.cases he (Fin.cases hy (fun i => nomatch i))))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

private def firstActionCongr {g a a' b b' e e' x x' y y' p p' s s' : Expression V}
    (ha : Reindexing.Equal (Ω := Ω) a a') (hb : Reindexing.Equal (Ω := Ω) b b') (he : Reindexing.Equal (Ω := Ω) e e')
    (hx : Reindexing.Equal (Ω := Ω) x x') (hy : Reindexing.Equal (Ω := Ω) y y')
    (hp : Reindexing.Equal (Ω := Ω) p p') (hs : Reindexing.Equal (Ω := Ω) s s') :
    Reindexing.Equal (Ω := Ω) (FiberPathEncoding.firstAction g a b e x y p s) (FiberPathEncoding.firstAction g a' b' e' x' y' p' s') := by
  have hbody := sBody (g := g) ha hb he hy
  exact sAp (.reflexive _) (sSigma ha hbody) ha (sPair ha hbody hx hp)
    (sPair ha hbody hy (sRefl hb (sApply ha hy he))) hs (sFirstBody ha hbody)

private def targetBodyCongr {g a a' b b' e e' x x' y y' p p' : Expression V}
    (ha : Reindexing.Equal (Ω := Ω) a a') (hb : Reindexing.Equal (Ω := Ω) b b') (he : Reindexing.Equal (Ω := Ω) e e')
    (hx : Reindexing.Equal (Ω := Ω) x x') (hy : Reindexing.Equal (Ω := Ω) y y') (hp : Reindexing.Equal (Ω := Ω) p p') :
    Reindexing.Equal (Ω := Ω) (FiberPathEncoding.targetBody g a b e x y p) (FiberPathEncoding.targetBody g a' b' e' x' y' p') := by
  have hq := sId ha hx hy
  have hw : Reindexing.Equal (Ω := Ω) (weaken g (identity a x y)) (weaken g (identity a' x' y')) :=
    Derivation.congruence (T := Reindexing.theory) (.inl (.inl .weaken)) (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hg := Reindexing.Equal.extend (.reflexive g) hq
  have hv : Reindexing.Equal (Ω := Ω) (generic g (identity a x y)) (generic g (identity a' x' y')) :=
    Derivation.congruence (T := Reindexing.theory) (.inl (.inl .generic)) (Fin.cases (.reflexive _) (Fin.cases hq (fun i => nomatch i)))
  have hl := sRecipe (Sigma.lift (.var 0) (.var 1) (.var 2) : Expression (Fin 3))
    ![extend g (identity a x y),a,weaken g (identity a x y)] ![extend g (identity a' x' y'),a',weaken g (identity a' x' y')]
    (Fin.cases hg (Fin.cases ha (Fin.cases hw (fun i => nomatch i))))
  have hl' : Reindexing.Equal (Ω := Ω) (Sigma.lift (extend g (identity a x y)) a (weaken g (identity a x y)))
      (Sigma.lift (extend g (identity a' x' y')) a' (weaken g (identity a' x' y'))) := by
    convert hl using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
  have hact := sAp hg (sSubTy ha hw) (sSubTy hb hw) (Reindexing.Equal.subTm hx hw) (Reindexing.Equal.subTm hy hw)
    hv (Reindexing.Equal.subTm he hl')
  exact sId (sSubTy (sId hb (sApply ha hx he) (sApply ha hy he)) hw) hact (Reindexing.Equal.subTm hp hw)

private def bodySubStable (hB : Reindexing.Ty (Ω := Ω) Γ B)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ) : Reindexing.Equal (Ω := Ω)
    (subTy (FiberPathEncoding.targetBody Γ A B e x y p) (Sigma.lift Δ (identity A x y) σ))
    (FiberPathEncoding.targetBody Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ)) := by
  let prem := reindexPremises Γ Δ A B e x y p σ
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (bodySub (hh 5) (hh 0) (hh 1) (hh 2) (hh 3) (hh 4))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hσ (fun i => nomatch i)))))))

private def familyOf {g a z : Expression V} (hz : Reindexing.Tm (Ω := Ω) g a z) : Reindexing.Ty (Ω := Ω) g a := by
  let prem : Fin 1 → Judgment V := ![term g a z]
  have hh : Tm (Ω := List.ofFn prem) g a z := .hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)
  exact cutBase prem hh.family (Fin.cases hz (fun i => nomatch i))
private def identitySubStable {g d a x y σ : Expression V}
    (hx : Reindexing.Tm (Ω := Ω) g a x) (hy : Reindexing.Tm (Ω := Ω) g a y) (hσ : Reindexing.Sub (Ω := Ω) d g σ) :
    Reindexing.Equal (Ω := Ω) (subTy (identity a x y) σ) (identity (subTy a σ) (subTm x σ) (subTm y σ)) := by
  let prem : Fin 3 → Judgment V := ![term g a x,term g a y,substitution d g σ]
  have hh (i : Fin 3) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (Sigma.Tm.identitySub (hh 0) (hh 1) (hh 2)) (Fin.cases hx (Fin.cases hy (Fin.cases hσ (fun i => nomatch i))))
private def genericPair {P s : Expression V} (hP : Reindexing.Ty (Ω := Ω) Γ P)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ) (hs : Reindexing.Tm (Ω := Ω) Δ (subTy P σ) s) :
    Reindexing.Equal (Ω := Ω) (subTm (generic Γ P) (pairSub P σ s)) s := by
  let prem : Fin 3 → Judgment V := ![family Γ P,substitution Δ Γ σ,term Δ (subTy P σ) s]
  have hh (i : Fin 3) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (Sigma.Ty.variablePair (hh 0) (hh 1) (hh 2)) (Fin.cases hP (Fin.cases hσ (Fin.cases hs (fun i => nomatch i))))

private def typeAtPair {P s : Expression V} (hP : Reindexing.Ty (Ω := Ω) Γ P) (hT : Reindexing.Ty (Ω := Ω) Γ T)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ) (hs : Reindexing.Tm (Ω := Ω) Δ (subTy P σ) s) :
    Reindexing.Equal (Ω := Ω) (subTy (subTy T (weaken Γ P)) (pairSub P σ s)) (subTy T σ) :=
  (Reindexing.Ty.subComp hT (Reindexing.Ty.weaken hP) (Reindexing.Sub.pair hP hσ hs)).transitive (sSubTy (.reflexive _) (weakenPair hP hσ hs))
private def termAtPair {P s : Expression V} (hP : Reindexing.Ty (Ω := Ω) Γ P) (ht : Reindexing.Tm (Ω := Ω) Γ T t)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ) (hs : Reindexing.Tm (Ω := Ω) Δ (subTy P σ) s) :
    Reindexing.Equal (Ω := Ω) (subTm (subTm t (weaken Γ P)) (pairSub P σ s)) (subTm t σ) :=
  (Reindexing.Tm.subComp ht (Reindexing.Ty.weaken hP) (Reindexing.Sub.pair hP hσ hs)).transitive (Reindexing.Equal.subTm (.reflexive _) (weakenPair hP hσ hs))

private def liftCompStable {G D E A σ τ : Expression V} (hs : Reindexing.Sub (Ω := Ω) D G σ)
    (ht : Reindexing.Sub (Ω := Ω) E D τ) (hA : Reindexing.Ty (Ω := Ω) G A) : Reindexing.Equal (Ω := Ω)
    (comp (Sigma.lift D A σ) (Sigma.lift E (subTy A σ) τ)) (Sigma.lift E A (comp σ τ)) := by
  let prem : Fin 3 → Judgment V := ![substitution D G σ,substitution E D τ,family G A]
  have hh (i : Fin 3) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (PathMapComparison.liftComp (hh 0) (hh 1) (hh 2)) (Fin.cases hs (Fin.cases ht (Fin.cases hA (fun i => nomatch i))))
private def liftCongrStable {g a σ τ : Expression V} (h : Reindexing.Equal (Ω := Ω) σ τ) :
    Reindexing.Equal (Ω := Ω) (Sigma.lift g a σ) (Sigma.lift g a τ) := by
  let prem : Fin 1 → Judgment V := ![.eq σ τ]
  have hh : Equal (Ω := List.ofFn prem) σ τ := .hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)
  exact cutBase prem (liftCongr (g := g) (a := a) hh) (Fin.cases h (fun i => nomatch i))
private def functionAtPair {P s : Expression V} (hP : Reindexing.Ty (Ω := Ω) Γ P) (hA : Reindexing.Ty (Ω := Ω) Γ A)
    (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ) (hs : Reindexing.Tm (Ω := Ω) Δ (subTy P σ) s) :
    Reindexing.Equal (Ω := Ω)
      (subTm (subTm e (Sigma.lift (extend Γ P) A (weaken Γ P)))
        (Sigma.lift Δ (subTy A (weaken Γ P)) (pairSub P σ s))) (subTm e (Sigma.lift Δ A σ)) := by
  have hw := Reindexing.Ty.weaken hP
  have hpair := Reindexing.Sub.pair hP hσ hs
  have hl := Reindexing.Sub.lift hw hA
  have hl' := Reindexing.Sub.lift hpair (Reindexing.Ty.substitute hA hw)
  exact (Reindexing.Tm.subComp he hl hl').transitive
    (Reindexing.Equal.subTm (.reflexive _) ((liftCompStable hw hpair hA).transitive (liftCongrStable (weakenPair hP hσ hs))))


private def encodeFirstStable {s : Expression V}
    (hB : Reindexing.Ty (Ω := Ω) Γ B) (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hs : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) s) : Reindexing.Equal (Ω := Ω)
    (sigmaFirst Γ (identity A x y) (FiberPathEncoding.targetBody Γ A B e x y p) (FiberPathEncoding.encode Γ A B e x y p s))
    (FiberPathEncoding.firstAction Γ A B e x y p s) := by
  let prem : Fin 6 → Judgment V := ![family Γ B,term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A x,term Γ A y,term Γ (FiberPathEncoding.imagePath Γ A B e x y) p,term Γ (FiberPathEncoding.source Γ A B e x y p) s]
  have hh (i : Fin 6) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutBase prem (FiberPathEncoding.encodeFirst (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (hh 5))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hs (fun i => nomatch i)))))))

/-- The actual closed-map application has the canonical pointwise E first coordinate. -/
def applyClosedFirstBaseData {s : Expression V}
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ)
    (hs : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.source Γ A B e x y p) σ) s) :
    Reindexing.Equal (Ω := Ω)
      (sigmaFirst Δ (identity (subTy A σ) (subTm x σ) (subTm y σ))
        (FiberPathEncoding.targetBody Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ))
        (applyClosed Γ A B e x y p σ s))
      (FiberPathEncoding.firstAction Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ) s) := by
  have hP := (FiberPathEncoding.leftTyped hB he hx hy hp).identity (FiberPathEncoding.rightTyped hB he hx hy)
  have hw := hP.weaken
  have hBw := hB.substitute hw
  have hew := FiberNormalization.pulledMapType hx.family hB he hw
  have hxw := hx.substitute hw
  have hyw := hy.substitute hw
  have hpw := FiberPathSubstitution.pathTyped hB he hx hy hp hw
  have hg := Reindexing.Tm.convert (Reindexing.retain hP.generic) (FiberPathSubstitution.sourceSub hB he hx hy hp hw)
  have hpair := Reindexing.Sub.pair (Reindexing.retain hP) hσ hs
  have hclosed := encodeTyped (Reindexing.retain hBw) (Reindexing.retain hew)
    (Reindexing.retain hxw) (Reindexing.retain hyw) (Reindexing.retain hpw) hg
  have hQw := hxw.identity hyw
  have hTw := FiberPathEncoding.targetBodyTyped hBw hew hxw hyw hpw
  have ha := typeAtPair (Reindexing.retain hP) (Reindexing.retain hx.family) hσ hs
  have hb := typeAtPair (Reindexing.retain hP) (Reindexing.retain hB) hσ hs
  have he' := functionAtPair (Reindexing.retain hP) (Reindexing.retain hx.family) (Reindexing.retain he) hσ hs
  have hx' := termAtPair (Reindexing.retain hP) (Reindexing.retain hx) hσ hs
  have hy' := termAtPair (Reindexing.retain hP) (Reindexing.retain hy) hσ hs
  have hp' := termAtPair (Reindexing.retain hP) (Reindexing.retain hp) hσ hs
  have hq := (identitySubStable (Reindexing.retain hxw) (Reindexing.retain hyw) hpair).transitive (sId ha hx' hy')
  have ht := (bodySubStable (Reindexing.retain hBw) (Reindexing.retain hew)
    (Reindexing.retain hxw) (Reindexing.retain hyw) (Reindexing.retain hpw) hpair).transitive
      (targetBodyCongr (g := Δ) ha hb he' hx' hy' hp')
  have hproj := sigmaFirstSub (Reindexing.retain hQw) (Reindexing.retain hTw) hclosed hpair
  have hbeta := Reindexing.Equal.subTm (encodeFirstStable (Reindexing.retain hBw) (Reindexing.retain hew)
    (Reindexing.retain hxw) (Reindexing.retain hyw) (Reindexing.retain hpw) hg) (.reflexive (pairSub (FiberPathEncoding.source Γ A B e x y p) σ s))
  have hnat := firstActionSub (Reindexing.retain hBw) (Reindexing.retain hew)
    (Reindexing.retain hxw) (Reindexing.retain hyw) (Reindexing.retain hpw) hg hpair
  have hnorm := firstActionCongr (g := Δ) ha hb he' hx' hy' hp' (genericPair (Reindexing.retain hP) hσ hs)
  exact (sFirst (g := Δ) hq.symmetric ht.symmetric (.reflexive _)).transitive
    (hproj.symmetric.transitive (hbeta.transitive (hnat.transitive hnorm)))

/-- Stable inputs are accepted through hypothesis substitution, preserving arbitrary Ω. -/
def applyClosedFirst {s : Expression V}
    (hB : Reindexing.Ty (Ω := Ω) Γ B) (he : Reindexing.Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Reindexing.Tm (Ω := Ω) Γ A x) (hy : Reindexing.Tm (Ω := Ω) Γ A y)
    (hp : Reindexing.Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hσ : Reindexing.Sub (Ω := Ω) Δ Γ σ)
    (hs : Reindexing.Tm (Ω := Ω) Δ (subTy (FiberPathEncoding.source Γ A B e x y p) σ) s) :
    Reindexing.Equal (Ω := Ω)
      (sigmaFirst Δ (identity (subTy A σ) (subTm x σ) (subTm y σ))
        (FiberPathEncoding.targetBody Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ))
        (applyClosed Γ A B e x y p σ s))
      (FiberPathEncoding.firstAction Δ (subTy A σ) (subTy B σ) (subTm e (Sigma.lift Δ A σ)) (subTm x σ) (subTm y σ) (subTm p σ) s) := by
  let prem : Fin 7 → Judgment V := ![family Γ B,term (extend Γ A) (subTy B (weaken Γ A)) e,
    term Γ A x,term Γ A y,term Γ (FiberPathEncoding.imagePath Γ A B e x y) p,substitution Δ Γ σ,
    term Δ (subTy (FiberPathEncoding.source Γ A B e x y p) σ) s]
  have hh (i : Fin 7) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
  exact cutStable prem (applyClosedFirstBaseData (hh 0) (hh 1) (hh 2) (hh 3) (hh 4) (Reindexing.retain (hh 5)) (Reindexing.retain (hh 6)))
    (Fin.cases hB (Fin.cases he (Fin.cases hx (Fin.cases hy (Fin.cases hp (Fin.cases hσ (Fin.cases hs (fun i => nomatch i))))))))

end SquareKit.Internal.DependentJudgments.Sigma.FiberPathClosure
