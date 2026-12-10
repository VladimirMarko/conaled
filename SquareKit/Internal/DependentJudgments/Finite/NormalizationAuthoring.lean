import SquareKit.Internal.DependentJudgments.Finite.Fibers
import SquareKit.Internal.DependentJudgments.Proposition.Normalization

/-! Original-context finite data supply the generic-index fiber and its witness. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Fiber.Normalization
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ A B C D e n d σ τ t : Expression V}

private def subTyCongr (hA : Equal (Ω := Ω) A B) (hσ : Equal (Ω := Ω) σ τ) :
    Equal (Ω := Ω) (subTy A σ) (subTy B τ) :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .subTy)))))))))
    (Fin.cases hA (Fin.cases hσ (fun j => Fin.elim0 j)))

private def extendCongr (hΓ : Equal (Ω := Ω) Γ Δ) (hA : Equal (Ω := Ω) A B) :
    Equal (Ω := Ω) (extend Γ A) (extend Δ B) :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .extend)))))))))
    (Fin.cases hΓ (Fin.cases hA (fun j => Fin.elim0 j)))

private def weakenCongr (hΓ : Equal (Ω := Ω) Γ Δ) (hA : Equal (Ω := Ω) A B) :
    Equal (Ω := Ω) (weaken Γ A) (weaken Δ B) :=
  Derivation.congruence (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .weaken)))))))))
    (Fin.cases hΓ (Fin.cases hA (fun j => Fin.elim0 j)))

private def termConvert (ht : Tm (Ω := Ω) Γ A t) (hΓ : Equal (Ω := Ω) Γ Δ)
    (hA : Equal (Ω := Ω) A B) : Tm (Ω := Ω) Δ B t :=
  Derivation.conversion (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .term)))))))))
    (Fin.cases hΓ (Fin.cases hA (Fin.cases (.reflexive t) (fun j => Fin.elim0 j)))) ht

private def imageRelationCodomain (h : Equal (Ω := Ω) C D) :
    Equal (Ω := Ω) (imageRelation Γ A C e) (imageRelation Γ A D e) :=
  Equal.identity (subTyCongr h (.reflexive _)) (.reflexive _) (.reflexive _)

private def injectivityContextCodomain (h : Equal (Ω := Ω) C D) :
    Equal (Ω := Ω) (injectivityContext Γ A C e) (injectivityContext Γ A D e) :=
  extendCongr (.reflexive _) (imageRelationCodomain h)

private def injectivityBodyCodomain (h : Equal (Ω := Ω) C D) :
    Equal (Ω := Ω) (injectivityBody Γ A C e) (injectivityBody Γ A D e) :=
  subTyCongr (.reflexive _) (weakenCongr (.reflexive _) (imageRelationCodomain h))

def pulledBound (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Tm (Ω := Ω) Δ (Finite.Syntax.base Δ) (subTm n σ) :=
  (hn.substitute hs).convert (baseSub hs)

def pulledFiniteMap (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e)
    (hs : Sub (Ω := Ω) Δ Γ σ) :
    Tm (Ω := Ω) (extend Δ (subTy A σ))
      (subTy (Finite.Syntax.fiber (subTm n σ)) (weaken Δ (subTy A σ))) (subTm e (lift Δ A σ)) :=
  (Fiber.pulledMapType hA (finiteType hn) he hs).convert (subTyCongr (finiteSub hn hs) (.reflexive _))

def pulledFiniteInjectivity (hA : Ty (Ω := Ω) Γ A)
    (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e)
    (hinj : Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e)
      (injectivityBody Γ A (Finite.Syntax.fiber n) e) d)
    (hs : Sub (Ω := Ω) Δ Γ σ) :
    Σ t, Tm (Ω := Ω)
      (injectivityContext Δ (subTy A σ) (Finite.Syntax.fiber (subTm n σ)) (subTm e (lift Δ A σ)))
      (injectivityBody Δ (subTy A σ) (Finite.Syntax.fiber (subTm n σ)) (subTm e (lift Δ A σ))) t := by
  let result := Fiber.pulledInjectivity hA (finiteType hn) he hinj hs
  exact ⟨result.1, termConvert result.2 (injectivityContextCodomain (finiteSub hn hs))
    (injectivityBodyCodomain (finiteSub hn hs))⟩

abbrev indexContext (Γ n : Expression V) := extend Γ (Finite.Syntax.fiber n)
abbrev indexProjection (Γ n : Expression V) := weaken Γ (Finite.Syntax.fiber n)
abbrev indexedDomain (Γ A n : Expression V) := subTy A (indexProjection Γ n)
abbrev indexedBound (Γ n : Expression V) := subTm n (indexProjection Γ n)
abbrev indexedMap (Γ A n e : Expression V) := subTm e (lift (indexContext Γ n) A (indexProjection Γ n))
abbrev indexedFiber (Γ A n e : Expression V) :=
  fiber (indexContext Γ n) (indexedDomain Γ A n) (Finite.Syntax.fiber (indexedBound Γ n))
    (indexedMap Γ A n e) (generic Γ (Finite.Syntax.fiber n))

def genericIndex (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) :
    Tm (Ω := Ω) (indexContext Γ n) (Finite.Syntax.fiber (indexedBound Γ n))
      (generic Γ (Finite.Syntax.fiber n)) :=
  (finiteType hn).generic.convert (finiteSub hn (finiteType hn).weaken)

def indexedFiberType (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e) :
    Ty (Ω := Ω) (indexContext Γ n) (indexedFiber Γ A n e) :=
  fiberType (hA.substitute (finiteType hn).weaken)
    (finiteType (pulledBound hn (finiteType hn).weaken))
    (pulledFiniteMap hA hn he (finiteType hn).weaken) (genericIndex hn)

/-- A generic index requires no original global element of the finite family. -/
def indexedFiberWitness (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e)
    (hinj : Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e)
      (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    Σ t, Tm (Ω := Ω) (indexContext Γ n) (isPropType (indexContext Γ n) (indexedFiber Γ A n e)) t :=
  finiteFiberIsProp (hA.substitute (finiteType hn).weaken)
    (pulledBound hn (finiteType hn).weaken) (pulledFiniteMap hA hn he (finiteType hn).weaken)
    (genericIndex hn) (pulledFiniteInjectivity hA hn he hinj (finiteType hn).weaken).2

abbrev indexedBody (Γ A n e : Expression V) :=
  fiberBody (indexContext Γ n) (indexedDomain Γ A n) (Finite.Syntax.fiber (indexedBound Γ n))
    (indexedMap Γ A n e) (generic Γ (Finite.Syntax.fiber n))

def indexedBodyType (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e) :
    Ty (Ω := Ω) (extend (indexContext Γ n) (indexedDomain Γ A n)) (indexedBody Γ A n e) :=
  fiberBodyType (hA.substitute (finiteType hn).weaken) (finiteType (pulledBound hn (finiteType hn).weaken))
    (pulledFiniteMap hA hn he (finiteType hn).weaken) (genericIndex hn)

private def subTarget {Θ : Expression V} (hs : Sub (Ω := Ω) Δ Γ σ) (h : Equal (Ω := Ω) Γ Θ) :
    Sub (Ω := Ω) Δ Θ σ :=
  Derivation.conversion (T := theory) (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl .substitution)))))))))
    (Fin.cases (.reflexive _) (Fin.cases h (Fin.cases (.reflexive _) (fun j => Fin.elim0 j)))) hs

/-- The original element and reflexivity give a fiber at its own finite index. -/
def originalGraphSection (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e) :
    Sub (Ω := Ω) (extend Γ A)
      (extend (extend (indexContext Γ n) (indexedDomain Γ A n)) (indexedBody Γ A n e))
      (graphSection Γ A (Finite.Syntax.fiber n) e) := by
  have hbody : Equal (Ω := Ω) (graphBody Γ A (Finite.Syntax.fiber n) e) (indexedBody Γ A n e) :=
    Equal.identity (subTyCongr (finiteSub hn (finiteType hn).weaken) (.reflexive _))
      (.reflexive _) (.reflexive _)
  exact subTarget (graphSectionSub hA (finiteType hn) he) (extendCongr (.reflexive _) hbody)

def originalGraphOver (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e) :
    Equal (Ω := Ω)
      (comp (comp (indexProjection Γ n)
        (comp (weaken (indexContext Γ n) (indexedDomain Γ A n))
          (weaken (extend (indexContext Γ n) (indexedDomain Γ A n)) (indexedBody Γ A n e))))
        (graphSection Γ A (Finite.Syntax.fiber n) e)) (weaken Γ A) := by
  have hbody : Equal (Ω := Ω) (graphBody Γ A (Finite.Syntax.fiber n) e) (indexedBody Γ A n e) :=
    Equal.identity (subTyCongr (finiteSub hn (finiteType hn).weaken) (.reflexive _))
      (.reflexive _) (.reflexive _)
  exact (Equal.comp (Equal.comp (.reflexive _) (Equal.comp (.reflexive _)
    (weakenCongr (.reflexive _) hbody.symmetric))) (.reflexive _)).transitive
      (graphSectionOver hA (finiteType hn) he)

def originalGraphRetraction (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e) :
    Equal (Ω := Ω)
      (comp (comp (lift (indexContext Γ n) A (indexProjection Γ n))
        (weaken (extend (indexContext Γ n) (indexedDomain Γ A n)) (indexedBody Γ A n e)))
        (graphSection Γ A (Finite.Syntax.fiber n) e)) (identitySub (extend Γ A)) := by
  have hbody : Equal (Ω := Ω) (graphBody Γ A (Finite.Syntax.fiber n) e) (indexedBody Γ A n e) :=
    Equal.identity (subTyCongr (finiteSub hn (finiteType hn).weaken) (.reflexive _))
      (.reflexive _) (.reflexive _)
  exact (Equal.comp (Equal.comp (.reflexive _) (weakenCongr (.reflexive _) hbody.symmetric))
    (.reflexive _)).transitive (graphSectionRetraction hA (finiteType hn) he)

def originalGraphIndex (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e) :
    Equal (Ω := Ω)
      (comp (comp (weaken (indexContext Γ n) (indexedDomain Γ A n))
        (weaken (extend (indexContext Γ n) (indexedDomain Γ A n)) (indexedBody Γ A n e)))
        (graphSection Γ A (Finite.Syntax.fiber n) e)) (graphBase Γ A (Finite.Syntax.fiber n) e) := by
  have hbody : Equal (Ω := Ω) (graphBody Γ A (Finite.Syntax.fiber n) e) (indexedBody Γ A n e) :=
    Equal.identity (subTyCongr (finiteSub hn (finiteType hn).weaken) (.reflexive _))
      (.reflexive _) (.reflexive _)
  exact (Equal.comp (Equal.comp (.reflexive _) (weakenCongr (.reflexive _) hbody.symmetric))
    (.reflexive _)).transitive (graphSectionIndex hA (finiteType hn) he)

def indexedBodyEqGraphBody (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) :
    Equal (Ω := Ω) (indexedBody Γ A n e) (graphBody Γ A (Finite.Syntax.fiber n) e) :=
  Equal.identity (subTyCongr (finiteSub hn (finiteType hn).weaken).symmetric (.reflexive _))
    (.reflexive _) (.reflexive _)

end SquareKit.Internal.DependentJudgments.Finite.Fiber.Normalization
