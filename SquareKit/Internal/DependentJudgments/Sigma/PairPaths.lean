import SquareKit.Internal.DependentJudgments.Sigma.PathAuthoring

/-! Source paths between dependent pairs and arbitrary Sigma elements. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ Θ Ξ A B C σ τ υ x y z p q t u D d : Expression V}
private def sigmaExtra (ax : Sigma.Axiom) (σ : Fin (Sigma.rule ax).parameterCount → Expression V)
    (h : ∀ i, Derivation theory Ω (((Sigma.rule ax).premise i).subst σ)) :
    Derivation theory Ω ((Sigma.rule ax).conclusion.subst σ) :=
  Derivation.rule (T := theory) (Sum.inr ax) σ h

def Ty.packOver (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B) :
    Equal (Ω := Ω) (Sigma.comp (Sigma.weaken Γ (Sigma.sigma A B)) (Sigma.pack A B))
      (Sigma.comp (Sigma.weaken Γ A) (Sigma.weaken (Sigma.extend Γ A) B)) := by
  have e := sigmaExtra (Ω := Ω) .packOver ![Γ,A,B]
    (Fin.cases (by simpa [Sigma.rule] using hA)
      (Fin.cases (by simpa [Sigma.rule] using hB) (fun i => nomatch i)))
  simpa [Sigma.rule] using e

abbrev packed (Γ A B σ b : Expression V) :=
  Sigma.subTm (Sigma.generic Γ (Sigma.sigma A B)) (Sigma.comp (Sigma.pack A B) (Sigma.pairSub B σ b))

private def packedOver (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B)
    (hs : Sub (Ω := Ω) Δ (Sigma.extend Γ A) σ) (hb : Tm (Ω := Ω) Δ (Sigma.subTy B σ) u) :
    Equal (Ω := Ω)
      (Sigma.comp (Sigma.weaken Γ (Sigma.sigma A B)) (Sigma.comp (Sigma.pack A B) (Sigma.pairSub B σ u)))
      (Sigma.comp (Sigma.weaken Γ A) σ) :=
  (Sub.assoc (hA.sigma hB).weaken (hA.pack hB) (Sub.pair hB hs hb)).symmetric.transitive
    ((Equal.comp (hA.packOver hB) (.reflexive _)).transitive
      ((Sub.assoc hA.weaken hB.weaken (Sub.pair hB hs hb)).transitive
        (Equal.comp (.reflexive _) (hB.weakenPair hs hb))))

def Tm.packed (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B)
    (hs : Sub (Ω := Ω) Δ (Sigma.extend Γ A) σ) (hb : Tm (Ω := Ω) Δ (Sigma.subTy B σ) u) :
    Tm (Ω := Ω) Δ (Sigma.subTy (Sigma.sigma A B) (Sigma.comp (Sigma.weaken Γ A) σ)) (packed Γ A B σ u) :=
  ((hA.sigma hB).generic.substitute ((hA.pack hB).comp (Sub.pair hB hs hb))).convert
    (((hA.sigma hB).subComp (hA.sigma hB).weaken ((hA.pack hB).comp (Sub.pair hB hs hb))).transitive
      (Equal.subTy (.reflexive _) (packedOver hA hB hs hb)))

private def packedSub (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B)
    (hs : Sub (Ω := Ω) Δ (Sigma.extend Γ A) σ) (hb : Tm (Ω := Ω) Δ (Sigma.subTy B σ) u)
    (ht : Sub (Ω := Ω) Θ Δ τ) :
    Equal (Ω := Ω) (Sigma.subTm (packed Γ A B σ u) τ)
      (packed Γ A B (Sigma.comp σ τ) (Sigma.subTm u τ)) :=
  ((hA.sigma hB).generic.subComp ((hA.pack hB).comp (Sub.pair hB hs hb)) ht).transitive
    (Equal.subTm (.reflexive _)
      ((Sub.assoc (hA.pack hB) (Sub.pair hB hs hb) ht).transitive
        (Equal.comp (.reflexive _) (hB.pairComp hs hb ht))))

abbrev pathProjection (Γ A a : Expression V) := Sigma.weaken (Sigma.extend Γ A) (pathFamily Γ A a)
abbrev basePath (Γ A a : Expression V) := Sigma.comp (Sigma.weaken Γ A) (pathProjection Γ A a)
abbrev liftPairLeft (Γ A B a b : Expression V) := Sigma.subTm (Sigma.pair Γ A B a b) (basePath Γ A a)
abbrev liftPairRight (Γ A B a b : Expression V) :=
  packed Γ A B (pathProjection Γ A a) (transportGeneric Γ A B a b)
abbrev liftPairMotive (Γ A B a b : Expression V) :=
  Sigma.identity (Sigma.subTy (Sigma.sigma A B) (basePath Γ A a))
    (liftPairLeft Γ A B a b) (liftPairRight Γ A B a b)

section Lift
variable {a b a' p : Expression V}
variable (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B)
  (ha : Tm (Ω := Ω) Γ A a) (hb : Tm (Ω := Ω) Γ (Sigma.subTy B (sectionSub Γ A a)) b)

private def basePathSub : Sub (Ω := Ω) (Sigma.path A a) Γ (basePath Γ A a) := hA.weaken.comp ha.pathProjection

private def basePathRoot : Equal (Ω := Ω) (Sigma.comp (basePath Γ A a) (Sigma.root A a)) (Sigma.identitySub Γ) :=
  (Sub.assoc hA.weaken ha.pathProjection ha.root).transitive
    ((Equal.comp (.reflexive _) ha.rootProjection).transitive ha.sectionWeaken)

def Tm.liftPairLeft : Tm (Ω := Ω) (Sigma.path A a) (Sigma.subTy (Sigma.sigma A B) (basePath Γ A a))
    (liftPairLeft Γ A B a b) :=
  (Tm.pair hA hB ha hb).substitute (basePathSub hA ha)

def Tm.liftPairRight : Tm (Ω := Ω) (Sigma.path A a) (Sigma.subTy (Sigma.sigma A B) (basePath Γ A a))
    (liftPairRight Γ A B a b) :=
  Tm.packed hA hB ha.pathProjection (Tm.transportGeneric hB ha hb)

private def liftPairLeftRoot : Equal (Ω := Ω) (Sigma.subTm (liftPairLeft Γ A B a b) (Sigma.root A a))
    (Sigma.pair Γ A B a b) :=
  ((Tm.pair hA hB ha hb).subComp (basePathSub hA ha) ha.root).transitive
    ((Equal.subTm (.reflexive _) (basePathRoot hA ha)).transitive (Tm.subId (Tm.pair hA hB ha hb)))

private def liftPairRightRoot : Equal (Ω := Ω) (Sigma.subTm (liftPairRight Γ A B a b) (Sigma.root A a))
    (Sigma.pair Γ A B a b) :=
  (packedSub hA hB ha.pathProjection (Tm.transportGeneric hB ha hb) ha.root).transitive
    (Equal.subTm (.reflexive _) (Equal.comp (.reflexive _)
      (Equal.pairSub (.reflexive _) ha.rootProjection (Tm.transportGenericRoot hB ha hb))))

private def liftPairTypeRoot : Equal (Ω := Ω)
    (Sigma.subTy (Sigma.subTy (Sigma.sigma A B) (basePath Γ A a)) (Sigma.root A a)) (Sigma.sigma A B) :=
  ((hA.sigma hB).subComp (basePathSub hA ha) ha.root).transitive
    ((Equal.subTy (.reflexive _) (basePathRoot hA ha)).transitive (Ty.subId (hA.sigma hB)))

private def liftPairMotiveRoot : Equal (Ω := Ω) (Sigma.subTy (liftPairMotive Γ A B a b) (Sigma.root A a))
    (Sigma.identity (Sigma.sigma A B) (Sigma.pair Γ A B a b) (Sigma.pair Γ A B a b)) :=
  ((Tm.liftPairLeft hA hB ha hb).identitySub (Tm.liftPairRight hA hB ha hb) ha.root).transitive
    (Equal.identity (liftPairTypeRoot hA hB ha) (liftPairLeftRoot hA hB ha hb) (liftPairRightRoot hA hB ha hb))

abbrev liftPairGeneric (Γ A B a b : Expression V) :=
  basedJ A a (liftPairMotive Γ A B a b) (Sigma.reflexivity (Sigma.sigma A B) (Sigma.pair Γ A B a b))

def Tm.liftPairGeneric : Tm (Ω := Ω) (Sigma.path A a) (liftPairMotive Γ A B a b) (liftPairGeneric Γ A B a b) :=
  ha.basedJ ((Tm.liftPairLeft hA hB ha hb).identity (Tm.liftPairRight hA hB ha hb))
    ((Tm.pair hA hB ha hb).reflexivity.convert (liftPairMotiveRoot hA hB ha hb).symmetric)


def liftPairGenericRoot : Equal (Ω := Ω)
    (subTm (liftPairGeneric Γ A B a b) (root A a))
    (reflexivity (Sigma.sigma A B) (Sigma.pair Γ A B a b)) :=
  ha.basedJBeta ((Tm.liftPairLeft hA hB ha hb).identity (Tm.liftPairRight hA hB ha hb))
    ((Tm.pair hA hB ha hb).reflexivity.convert (liftPairMotiveRoot hA hB ha hb).symmetric)

variable (ha' : Tm (Ω := Ω) Γ A a') (hp : Tm (Ω := Ω) Γ (identity A a a') p)

private def basePathEndpoint : Equal (Ω := Ω) (comp (basePath Γ A a) (endpoint Γ A a a' p)) (identitySub Γ) :=
  (Sub.assoc hA.weaken ha.pathProjection (ha.endpoint ha' hp)).transitive
    ((Equal.comp (.reflexive _) (ha.endpointProjection ha' hp)).transitive ha'.sectionWeaken)

private def liftPairLeftEndpoint : Equal (Ω := Ω) (subTm (liftPairLeft Γ A B a b) (endpoint Γ A a a' p))
    (Sigma.pair Γ A B a b) :=
  ((Tm.pair hA hB ha hb).subComp (basePathSub hA ha) (ha.endpoint ha' hp)).transitive
    ((Equal.subTm (.reflexive _) (basePathEndpoint hA ha ha' hp)).transitive (Tm.subId (Tm.pair hA hB ha hb)))

private def liftPairRightEndpoint : Equal (Ω := Ω) (subTm (liftPairRight Γ A B a b) (endpoint Γ A a a' p))
    (Sigma.pair Γ A B a' (transport Γ A B a a' p b)) :=
  (packedSub hA hB ha.pathProjection (Tm.transportGeneric hB ha hb) (ha.endpoint ha' hp)).transitive
    (Equal.subTm (.reflexive _) (Equal.comp (.reflexive _)
      (Equal.pairSub (.reflexive _) (ha.endpointProjection ha' hp) (.reflexive _))))

private def liftPairTypeEndpoint : Equal (Ω := Ω)
    (subTy (subTy (Sigma.sigma A B) (basePath Γ A a)) (endpoint Γ A a a' p)) (Sigma.sigma A B) :=
  ((hA.sigma hB).subComp (basePathSub hA ha) (ha.endpoint ha' hp)).transitive
    ((Equal.subTy (.reflexive _) (basePathEndpoint hA ha ha' hp)).transitive (Ty.subId (hA.sigma hB)))

private def liftPairMotiveEndpoint : Equal (Ω := Ω) (subTy (liftPairMotive Γ A B a b) (endpoint Γ A a a' p))
    (identity (Sigma.sigma A B) (Sigma.pair Γ A B a b) (Sigma.pair Γ A B a' (transport Γ A B a a' p b))) :=
  ((Tm.liftPairLeft hA hB ha hb).identitySub (Tm.liftPairRight hA hB ha hb) (ha.endpoint ha' hp)).transitive
    (Equal.identity (liftPairTypeEndpoint hA hB ha ha' hp)
      (liftPairLeftEndpoint hA hB ha hb ha' hp) (liftPairRightEndpoint hA hB ha hb ha' hp))

abbrev liftPair (Γ A B a b a' p : Expression V) :=
  subTm (liftPairGeneric Γ A B a b) (endpoint Γ A a a' p)

def Tm.liftPair (hp : Tm (Ω := Ω) Γ (Sigma.identity A a a') p) : Tm (Ω := Ω) Γ
    (Sigma.identity (Sigma.sigma A B) (Sigma.pair Γ A B a b)
      (Sigma.pair Γ A B a' (Sigma.transport Γ A B a a' p b))) (Sigma.liftPair Γ A B a b a' p) :=
  ((Tm.liftPairGeneric hA hB ha hb).substitute (ha.endpoint ha' hp)).convert
    (liftPairMotiveEndpoint hA hB ha hb ha' hp)
end Lift



section Fiber
variable {a b b' q : Expression V}
variable (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (extend Γ A) B)
  (ha : Tm (Ω := Ω) Γ A a)

abbrev fiberTy (Γ A B a : Expression V) := subTy B (sectionSub Γ A a)
abbrev fiberPairMap (Γ A B a : Expression V) :=
  comp (sectionSub Γ A a) (weaken Γ (fiberTy Γ A B a))
abbrev fiberPairFunction (Γ A B a : Expression V) :=
  packed Γ A B (fiberPairMap Γ A B a) (generic Γ (fiberTy Γ A B a))

private def fiberTyDerivation : Ty (Ω := Ω) Γ (fiberTy Γ A B a) := hB.substitute ha.section

private def fiberPairMapDerivation : Sub (Ω := Ω) (extend Γ (fiberTy Γ A B a))
    (extend Γ A) (fiberPairMap Γ A B a) := ha.section.comp (fiberTyDerivation hB ha).weaken

private def fiberGeneric : Tm (Ω := Ω) (extend Γ (fiberTy Γ A B a))
    (subTy B (fiberPairMap Γ A B a)) (generic Γ (fiberTy Γ A B a)) :=
  (fiberTyDerivation hB ha).generic.convert (hB.subComp ha.section (fiberTyDerivation hB ha).weaken)

private def fiberPairOver : Equal (Ω := Ω) (comp (weaken Γ A) (fiberPairMap Γ A B a))
    (weaken Γ (fiberTy Γ A B a)) :=
  (Sub.assoc hA.weaken ha.section (fiberTyDerivation hB ha).weaken).symmetric.transitive
    ((Equal.comp ha.sectionWeaken (.reflexive _)).transitive (Sub.idLeft (fiberTyDerivation hB ha).weaken))

def Tm.fiberPairFunction : Tm (Ω := Ω) (Sigma.extend Γ (fiberTy Γ A B a))
    (subTy (Sigma.sigma A B) (Sigma.weaken Γ (fiberTy Γ A B a))) (fiberPairFunction Γ A B a) :=
  (Tm.packed hA hB (fiberPairMapDerivation hB ha) (fiberGeneric hB ha)).convert
    (Equal.subTy (.reflexive _) (fiberPairOver hA hB ha))

variable (hb : Tm (Ω := Ω) Γ (fiberTy Γ A B a) b)

private def fiberPairMapSection : Equal (Ω := Ω)
    (comp (fiberPairMap Γ A B a) (sectionSub Γ (fiberTy Γ A B a) b)) (sectionSub Γ A a) :=
  (Sub.assoc ha.section (fiberTyDerivation hB ha).weaken hb.section).transitive
    ((Equal.comp (.reflexive _) hb.sectionWeaken).transitive ha.section.idRight)

private def fiberPairApply : Equal (Ω := Ω) (ordinaryApply Γ (fiberTy Γ A B a) b (fiberPairFunction Γ A B a))
    (Sigma.pair Γ A B a b) :=
  (packedSub hA hB (fiberPairMapDerivation hB ha) (fiberGeneric hB ha) hb.section).transitive
    (Equal.subTm (.reflexive _) (Equal.comp (.reflexive _)
      (Equal.pairSub (.reflexive _) (fiberPairMapSection hB ha hb) hb.sectionGeneric)))

variable (hb' : Tm (Ω := Ω) Γ (fiberTy Γ A B a) b')
  (hq : Tm (Ω := Ω) Γ (identity (fiberTy Γ A B a) b b') q)

abbrev fiberPairPath (Γ A B a b b' q : Expression V) :=
  ordinaryAp Γ (fiberTy Γ A B a) (Sigma.sigma A B) b b' q (fiberPairFunction Γ A B a)

def Tm.fiberPairPath (hq : Tm (Ω := Ω) Γ (Sigma.identity (fiberTy Γ A B a) b b') q) : Tm (Ω := Ω) Γ
    (Sigma.identity (Sigma.sigma A B) (Sigma.pair Γ A B a b) (Sigma.pair Γ A B a b'))
    (Sigma.fiberPairPath Γ A B a b b' q) :=
  (Tm.ordinaryAp (hA.sigma hB) (Tm.fiberPairFunction hA hB ha) hb hb' hq).convert
    (Equal.identity (.reflexive _) (fiberPairApply hA hB ha hb) (fiberPairApply hA hB ha hb'))
end Fiber

abbrev pairPath (Γ A B a b a' b' p q : Expression V) :=
  concat Γ (Sigma.sigma A B) (Sigma.pair Γ A B a b)
    (Sigma.pair Γ A B a' (transport Γ A B a a' p b)) (Sigma.pair Γ A B a' b')
    (liftPair Γ A B a b a' p) (fiberPairPath Γ A B a' (transport Γ A B a a' p b) b' q)


def Tm.pairPath {a b a' b' p q : Expression V}
    (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B)
    (ha : Tm (Ω := Ω) Γ A a) (hb : Tm (Ω := Ω) Γ (fiberTy Γ A B a) b)
    (ha' : Tm (Ω := Ω) Γ A a') (hb' : Tm (Ω := Ω) Γ (fiberTy Γ A B a') b')
    (hp : Tm (Ω := Ω) Γ (Sigma.identity A a a') p)
    (hq : Tm (Ω := Ω) Γ (Sigma.identity (fiberTy Γ A B a')
      (Sigma.transport Γ A B a a' p b) b') q) :
    Tm (Ω := Ω) Γ (Sigma.identity (Sigma.sigma A B)
      (Sigma.pair Γ A B a b) (Sigma.pair Γ A B a' b')) (pairPath Γ A B a b a' b' p q) :=
  Tm.concat (Tm.pair hA hB ha hb)
    (Tm.pair hA hB ha' (Tm.transport hB ha ha' hp hb)) (Tm.pair hA hB ha' hb')
    (Tm.liftPair hA hB ha hb ha' hp)
    (Tm.fiberPairPath hA hB ha' (Tm.transport hB ha ha' hp hb) hb' hq)

abbrev pairwiseDuplicate (Γ A : Expression V) := subTy A (weaken Γ A)
abbrev pairwiseContext (Γ A : Expression V) := extend (extend Γ A) (pairwiseDuplicate Γ A)
abbrev pairwiseBody (Γ A : Expression V) :=
  identity (subTy (pairwiseDuplicate Γ A) (weaken (extend Γ A) (pairwiseDuplicate Γ A)))
    (subTm (generic Γ A) (weaken (extend Γ A) (pairwiseDuplicate Γ A)))
    (generic (extend Γ A) (pairwiseDuplicate Γ A))
abbrev pairwiseMap (Γ A σ x y : Expression V) :=
  pairSub (pairwiseDuplicate Γ A) (pairSub A σ x) y
abbrev pairwiseApply (Γ A σ x y d : Expression V) := subTm d (pairwiseMap Γ A σ x y)

section Pairwise
variable (hA : Ty (Ω := Ω) Γ A) (hs : Sub (Ω := Ω) Δ Γ σ)
  (hx : Tm (Ω := Ω) Δ (subTy A σ) x) (hy : Tm (Ω := Ω) Δ (subTy A σ) y)

def pairwiseDuplicateDerivation : Ty (Ω := Ω) (extend Γ A) (pairwiseDuplicate Γ A) :=
  hA.substitute hA.weaken

private def pairwiseSecondType : Equal (Ω := Ω) (subTy (pairwiseDuplicate Γ A) (pairSub A σ x)) (subTy A σ) :=
  (hA.subComp hA.weaken (Sub.pair hA hs hx)).transitive
    (Equal.subTy (.reflexive _) (hA.weakenPair hs hx))

private def pairwiseSecond : Tm (Ω := Ω) Δ (subTy (pairwiseDuplicate Γ A) (pairSub A σ x)) y :=
  hy.convert (pairwiseSecondType hA hs hx).symmetric

private def pairwiseMapDerivation : Sub (Ω := Ω) Δ (pairwiseContext Γ A) (pairwiseMap Γ A σ x y) :=
  Sub.pair (pairwiseDuplicateDerivation hA) (Sub.pair hA hs hx) (pairwiseSecond hA hs hx hy)

private def pairwiseMapFirst : Equal (Ω := Ω)
    (comp (weaken (extend Γ A) (pairwiseDuplicate Γ A)) (pairwiseMap Γ A σ x y)) (pairSub A σ x) :=
  (pairwiseDuplicateDerivation hA).weakenPair (Sub.pair hA hs hx) (pairwiseSecond hA hs hx hy)

private def pairwiseLeftValue : Equal (Ω := Ω)
    (subTm (subTm (generic Γ A) (weaken (extend Γ A) (pairwiseDuplicate Γ A)))
      (pairwiseMap Γ A σ x y)) x :=
  (hA.generic.subComp (pairwiseDuplicateDerivation hA).weaken (pairwiseMapDerivation hA hs hx hy)).transitive
    ((Equal.subTm (.reflexive _) (pairwiseMapFirst hA hs hx hy)).transitive (hA.variablePair hs hx))

private def pairwiseRightValue : Equal (Ω := Ω)
    (subTm (generic (extend Γ A) (pairwiseDuplicate Γ A)) (pairwiseMap Γ A σ x y)) y :=
  (pairwiseDuplicateDerivation hA).variablePair (Sub.pair hA hs hx) (pairwiseSecond hA hs hx hy)

private def pairwiseValueType : Equal (Ω := Ω)
    (subTy (subTy (pairwiseDuplicate Γ A) (weaken (extend Γ A) (pairwiseDuplicate Γ A)))
      (pairwiseMap Γ A σ x y)) (subTy A σ) :=
  ((pairwiseDuplicateDerivation hA).subComp (pairwiseDuplicateDerivation hA).weaken
    (pairwiseMapDerivation hA hs hx hy)).transitive
    ((Equal.subTy (.reflexive _) (pairwiseMapFirst hA hs hx hy)).transitive (pairwiseSecondType hA hs hx))

private def pairwiseBodySub : Equal (Ω := Ω) (subTy (pairwiseBody Γ A) (pairwiseMap Γ A σ x y))
    (identity (subTy A σ) x y) :=
  ((hA.generic.substitute (pairwiseDuplicateDerivation hA).weaken).identitySub
    (pairwiseDuplicateDerivation hA).generic (pairwiseMapDerivation hA hs hx hy)).transitive
    (Equal.identity (pairwiseValueType hA hs hx hy) (pairwiseLeftValue hA hs hx hy) (pairwiseRightValue hA hs hx hy))

def Tm.pairwiseApply (hd : Tm (Ω := Ω) (pairwiseContext Γ A) (pairwiseBody Γ A) d) :
    Tm (Ω := Ω) Δ (Sigma.identity (subTy A σ) x y) (Sigma.pairwiseApply Γ A σ x y d) :=
  (hd.substitute (pairwiseMapDerivation hA hs hx hy)).convert (pairwiseBodySub hA hs hx hy)
end Pairwise

abbrev propFiberPairPath (Γ A B a b a' b' p d : Expression V) :=
  pairPath Γ A B a b a' b' p
    (pairwiseApply (extend Γ A) B (sectionSub Γ A a') (transport Γ A B a a' p b) b' d)

def Tm.propFiberPairPath {a b a' b' p d : Expression V}
    (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B)
    (ha : Tm (Ω := Ω) Γ A a) (hb : Tm (Ω := Ω) Γ (fiberTy Γ A B a) b)
    (ha' : Tm (Ω := Ω) Γ A a') (hb' : Tm (Ω := Ω) Γ (fiberTy Γ A B a') b')
    (hp : Tm (Ω := Ω) Γ (Sigma.identity A a a') p)
    (hprop : Tm (Ω := Ω) (pairwiseContext (Sigma.extend Γ A) B)
      (pairwiseBody (Sigma.extend Γ A) B) d) :
    Tm (Ω := Ω) Γ (Sigma.identity (Sigma.sigma A B)
      (Sigma.pair Γ A B a b) (Sigma.pair Γ A B a' b')) (propFiberPairPath Γ A B a b a' b' p d) :=
  Tm.pairPath hA hB ha hb ha' hb' hp
    (Tm.pairwiseApply hB ha'.section (Tm.transport hB ha ha' hp hb) hb' hprop)


def Ty.unpackOver (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B) :
    Equal (Ω := Ω)
      (comp (comp (Sigma.weaken Γ A) (Sigma.weaken (Sigma.extend Γ A) B)) (Sigma.unpack A B))
      (Sigma.weaken Γ (Sigma.sigma A B)) :=
  (Equal.comp (hA.packOver hB).symmetric (.reflexive _)).transitive
    ((Sub.assoc (hA.sigma hB).weaken (hA.pack hB) (hA.unpack hB)).transitive
      ((Equal.comp (.reflexive _) (hA.eta hB)).transitive (hA.sigma hB).weaken.idRight))

abbrev sigmaUnpackSub (Γ A B z : Expression V) := comp (Sigma.unpack A B) (sectionSub Γ (Sigma.sigma A B) z)
abbrev sigmaFirstSub (Γ A B z : Expression V) := comp (weaken (extend Γ A) B) (sigmaUnpackSub Γ A B z)
abbrev sigmaFirst (Γ A B z : Expression V) := subTm (generic Γ A) (sigmaFirstSub Γ A B z)
abbrev sigmaSecond (Γ A B z : Expression V) := subTm (generic (extend Γ A) B) (sigmaUnpackSub Γ A B z)

section Projections
variable (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (extend Γ A) B)
    (hz : Tm (Ω := Ω) Γ (Sigma.sigma A B) z)

private def sigmaUnpackSubDerivation : Sub (Ω := Ω) Γ (Sigma.branchContext Γ A B) (sigmaUnpackSub Γ A B z) :=
  (hA.unpack hB).comp hz.section

private def sigmaFirstSubDerivation : Sub (Ω := Ω) Γ (extend Γ A) (sigmaFirstSub Γ A B z) :=
  hB.weaken.comp (sigmaUnpackSubDerivation hA hB hz)

private def sigmaFirstBase : Equal (Ω := Ω) (comp (weaken Γ A) (sigmaFirstSub Γ A B z)) (identitySub Γ) :=
  (Sub.assoc hA.weaken hB.weaken (sigmaUnpackSubDerivation hA hB hz)).symmetric.transitive
    ((Sub.assoc (hA.weaken.comp hB.weaken) (hA.unpack hB) hz.section).symmetric.transitive
      ((Equal.comp (hA.unpackOver hB) (.reflexive _)).transitive hz.sectionWeaken))

def Tm.sigmaFirst : Tm (Ω := Ω) Γ A (Sigma.sigmaFirst Γ A B z) :=
  (hA.generic.substitute (sigmaFirstSubDerivation hA hB hz)).convert
    ((hA.subComp hA.weaken (sigmaFirstSubDerivation hA hB hz)).transitive
      ((Equal.subTy (.reflexive _) (sigmaFirstBase hA hB hz)).transitive hA.subId))

private def sigmaFirstSection : Equal (Ω := Ω) (sectionSub Γ A (Sigma.sigmaFirst Γ A B z)) (sigmaFirstSub Γ A B z) :=
  (Equal.pairSub (.reflexive _) (sigmaFirstBase hA hB hz).symmetric (.reflexive _)).transitive
    (hA.pairEta (sigmaFirstSubDerivation hA hB hz))

def Tm.sigmaSecond : Tm (Ω := Ω) Γ (fiberTy Γ A B (Sigma.sigmaFirst Γ A B z)) (Sigma.sigmaSecond Γ A B z) :=
  (hB.generic.substitute (sigmaUnpackSubDerivation hA hB hz)).convert
    ((hB.subComp hB.weaken (sigmaUnpackSubDerivation hA hB hz)).transitive
      (Equal.subTy (.reflexive _) (sigmaFirstSection hA hB hz).symmetric))

private def sigmaComponentsSub : Equal (Ω := Ω)
    (pairSub B (sectionSub Γ A (Sigma.sigmaFirst Γ A B z)) (Sigma.sigmaSecond Γ A B z)) (sigmaUnpackSub Γ A B z) :=
  (Equal.pairSub (.reflexive _) (sigmaFirstSection hA hB hz) (.reflexive _)).transitive
    (hB.pairEta (sigmaUnpackSubDerivation hA hB hz))

private def sigmaReconstructSub : Equal (Ω := Ω)
    (comp (Sigma.pack A B) (pairSub B (sectionSub Γ A (Sigma.sigmaFirst Γ A B z)) (Sigma.sigmaSecond Γ A B z)))
    (sectionSub Γ (Sigma.sigma A B) z) :=
  (Equal.comp (.reflexive _) (sigmaComponentsSub hA hB hz)).transitive
    ((Sub.assoc (hA.pack hB) (hA.unpack hB) hz.section).symmetric.transitive
      ((Equal.comp (hA.eta hB) (.reflexive _)).transitive hz.section.idLeft))

def sigmaReconstruct : Equal (Ω := Ω)
    (Sigma.pair Γ A B (Sigma.sigmaFirst Γ A B z) (Sigma.sigmaSecond Γ A B z)) z :=
  (Equal.subTm (.reflexive _) (sigmaReconstructSub hA hB hz)).transitive hz.sectionGeneric
end Projections

abbrev propFiberPath (Γ A B z w p d : Expression V) :=
  propFiberPairPath Γ A B (Sigma.sigmaFirst Γ A B z) (Sigma.sigmaSecond Γ A B z)
    (Sigma.sigmaFirst Γ A B w) (Sigma.sigmaSecond Γ A B w) p d

def Tm.propFiberPath {z w p d : Expression V}
    (hA : Ty (Ω := Ω) Γ A) (hB : Ty (Ω := Ω) (Sigma.extend Γ A) B)
    (hz : Tm (Ω := Ω) Γ (Sigma.sigma A B) z) (hw : Tm (Ω := Ω) Γ (Sigma.sigma A B) w)
    (hp : Tm (Ω := Ω) Γ (Sigma.identity A (Sigma.sigmaFirst Γ A B z) (Sigma.sigmaFirst Γ A B w)) p)
    (hprop : Tm (Ω := Ω) (pairwiseContext (Sigma.extend Γ A) B)
      (pairwiseBody (Sigma.extend Γ A) B) d) :
    Tm (Ω := Ω) Γ (Sigma.identity (Sigma.sigma A B) z w) (Sigma.propFiberPath Γ A B z w p d) :=
  (Tm.propFiberPairPath hA hB (Tm.sigmaFirst hA hB hz) (Tm.sigmaSecond hA hB hz)
    (Tm.sigmaFirst hA hB hw) (Tm.sigmaSecond hA hB hw) hp hprop).convert
    (Equal.identity (.reflexive _) (sigmaReconstruct hA hB hz) (sigmaReconstruct hA hB hw))

end SquareKit.Internal.DependentJudgments.Sigma
