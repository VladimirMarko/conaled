import SquareKit.Internal.DependentJudgments.Finite.NormalizationAuthoring

/-! Finite predicate codes and recovery derived from original-context embedding data. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Fiber.Normalization
open GuardedTheory
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A n e d : Expression V}

abbrev normalCode (Γ A n e : Expression V) := collect (Finite.Syntax.fiber n) (indexedFiber Γ A n e)
abbrev normalBody (Γ A n e : Expression V) := decoded (Finite.Syntax.fiber n) (indexedFiber Γ A n e)
abbrev normalDomain (Γ A n e : Expression V) := sigma (Finite.Syntax.fiber n) (normalBody Γ A n e)
abbrev recoveredFiber (Γ A n e : Expression V) :=
  eliminate (indexedFiber Γ A n e) (indexedFiber Γ A n e)
    (generic (indexContext Γ n) (indexedFiber Γ A n e))

variable (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e)

/-- Collect the fibers of the original map without deciding membership. -/
def normalCodeTerm : Tm (Ω := Ω) Γ (codes (Finite.Syntax.fiber n)) (normalCode Γ A n e) :=
  collectedCode (finiteType hn) (indexedFiberType hA hn he)

def normalBodyType : Ty (Ω := Ω) (indexContext Γ n) (normalBody Γ A n e) :=
  decodedType (finiteType hn) (indexedFiberType hA hn he)

def normalDomainType : Ty (Ω := Ω) Γ (normalDomain Γ A n e) :=
  (finiteType hn).sigma (normalBodyType hA hn he)

def normalBodyEqTrunc : Equal (Ω := Ω) (normalBody Γ A n e) (trunc (indexedFiber Γ A n e)) :=
  collectBeta (finiteType hn) (indexedFiberType hA hn he)

variable (hinj : Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e)
    (injectivityBody Γ A (Finite.Syntax.fiber n) e) d)

/-- The original injectivity witness justifies recovery at the generic index. -/
def recoveredFiberTerm :
    Tm (Ω := Ω) (extend (indexContext Γ n) (normalBody Γ A n e))
      (subTy (indexedFiber Γ A n e) (weaken (indexContext Γ n) (normalBody Γ A n e)))
      (recoveredFiber Γ A n e) :=
  decodedRecovery (finiteType hn) (indexedFiberType hA hn he) (indexedFiberWitness hA hn he hinj).2

/-- Introducing a fiber witness and recovering it computes to that witness. -/
def recoveredFiberBeta :
    Equal (Ω := Ω) (subTm (recoveredFiber Γ A n e) (introMap (indexedFiber Γ A n e)))
      (generic (indexContext Γ n) (indexedFiber Γ A n e)) :=
  decodedRecoveryBeta (finiteType hn) (indexedFiberType hA hn he) (indexedFiberWitness hA hn he hinj).2


abbrev recoverSub (Γ A n e : Expression V) :=
  pair (indexedFiber Γ A n e) (weaken (indexContext Γ n) (normalBody Γ A n e)) (recoveredFiber Γ A n e)

abbrev fiberToOriginal (Γ A n e : Expression V) :=
  comp (lift (indexContext Γ n) A (indexProjection Γ n))
    (comp (weaken (extend (indexContext Γ n) (indexedDomain Γ A n)) (indexedBody Γ A n e))
      (unpack (indexedDomain Γ A n) (indexedBody Γ A n e)))

private def fiberToOriginalSub : Sub (Ω := Ω) (extend (indexContext Γ n) (indexedFiber Γ A n e))
    (extend Γ A) (fiberToOriginal Γ A n e) := by
  have hindex := finiteType hn
  have hdomain := hA.substitute hindex.weaken
  have hbody := indexedBodyType hA hn he
  exact (hindex.weaken.lift hA).comp (hbody.weaken.comp (hdomain.unpack hbody))

private def fiberToOriginalOver : Equal (Ω := Ω)
    (comp (weaken Γ A) (fiberToOriginal Γ A n e))
    (comp (indexProjection Γ n) (weaken (indexContext Γ n) (indexedFiber Γ A n e))) := by
  have hc := finiteType hn
  have ha := hA.substitute hc.weaken
  have hb := indexedBodyType hA hn he
  have hu := ha.unpack hb
  have rest := (hc.weaken.assoc ha.weaken (hb.weaken.comp hu)).transitive
    (Equal.comp (.reflexive _) ((ha.weaken.assoc hb.weaken hu).symmetric.transitive (ha.unpackOver hb)))
  exact Sub.overComp hA.weaken (hc.weaken.lift hA) (hb.weaken.comp hu) (hc.weaken.liftOver hA) rest

/-- Recover a fiber, discard its index equation, and return its original domain element. -/
abbrev reverseMap (Γ A n e : Expression V) :=
  comp (comp (fiberToOriginal Γ A n e) (recoverSub Γ A n e))
    (unpack (Finite.Syntax.fiber n) (normalBody Γ A n e))

def reverseMapSub : Sub (Ω := Ω) (extend Γ (normalDomain Γ A n e)) (extend Γ A) (reverseMap Γ A n e) :=
  ((fiberToOriginalSub hA hn he).comp
    (decodedRecoverySub (finiteType hn) (indexedFiberType hA hn he) (indexedFiberWitness hA hn he hinj).2)).comp
    ((finiteType hn).unpack (normalBodyType hA hn he))

/-- Recovery preserves the original base context. -/
def reverseMapOver : Equal (Ω := Ω) (comp (weaken Γ A) (reverseMap Γ A n e))
    (weaken Γ (normalDomain Γ A n e)) := by
  have hc := finiteType hn
  have hf := indexedFiberType hA hn he
  have hh := normalBodyType hA hn he
  have hw := (indexedFiberWitness hA hn he hinj).2
  have hr := decodedRecoverySub hc hf hw
  have hfirst := Sub.overComp hA.weaken (fiberToOriginalSub hA hn he) hr (fiberToOriginalOver hA hn he)
    ((hc.weaken.assoc hf.weaken hr).transitive (Equal.comp (.reflexive _) (decodedRecoveryProjection hc hf hw)))
  exact Sub.overComp hA.weaken ((fiberToOriginalSub hA hn he).comp hr) (hc.unpack hh) hfirst (hc.unpackOver hh)

/-- Map an original element to its index and the proposition that its fiber is inhabited. -/
abbrev forwardMap (Γ A n e : Expression V) :=
  comp (pack (Finite.Syntax.fiber n) (normalBody Γ A n e))
    (comp (introMap (indexedFiber Γ A n e))
      (comp (pack (indexedDomain Γ A n) (indexedBody Γ A n e))
        (graphSection Γ A (Finite.Syntax.fiber n) e)))

def forwardMapSub : Sub (Ω := Ω) (extend Γ A) (extend Γ (normalDomain Γ A n e)) (forwardMap Γ A n e) :=
  ((finiteType hn).pack (normalBodyType hA hn he)).comp
    ((encode (finiteType hn) (indexedFiberType hA hn he)).comp
      (((hA.substitute (finiteType hn).weaken).pack (indexedBodyType hA hn he)).comp
        (originalGraphSection hA hn he)))

/-- Encoding preserves the original base context. -/
def forwardMapOver : Equal (Ω := Ω) (comp (weaken Γ (normalDomain Γ A n e)) (forwardMap Γ A n e))
    (weaken Γ A) := by
  have hc := finiteType hn
  have ha := hA.substitute hc.weaken
  have hb := indexedBodyType hA hn he
  have hf := indexedFiberType hA hn he
  have hh := normalBodyType hA hn he
  have hg := originalGraphSection hA hn he
  have hp := ha.pack hb
  have hi := encode hc hf
  have hpack := (hc.weaken.assoc hf.weaken hp).transitive
    (Equal.comp (.reflexive _) (ha.packOver hb))
  have hgraph := Sub.overComp (hc.weaken.comp hf.weaken) hp hg hpack (originalGraphOver hA hn he)
  have hintro := (hc.weaken.assoc hh.weaken hi).transitive (Equal.comp (.reflexive _) (encodeOver hc hf))
  have hmiddle := Sub.overComp (hc.weaken.comp hh.weaken) hi (hp.comp hg) hintro hgraph
  exact Sub.overComp (hc.sigma hh).weaken (hc.pack hh) (hi.comp (hp.comp hg)) (hc.packOver hh) hmiddle

/-- Recovery is a source retraction of encoding on the entire fiber context. -/
def recoveryEncode : Equal (Ω := Ω)
    (comp (recoverSub Γ A n e) (introMap (indexedFiber Γ A n e)))
    (identitySub (extend (indexContext Γ n) (indexedFiber Γ A n e))) :=
  coordinateRetraction (indexedFiberType hA hn he) (normalBodyType hA hn he)
    (encode (finiteType hn) (indexedFiberType hA hn he)) (recoveredFiberTerm hA hn he hinj)
    (encodeOver (finiteType hn) (indexedFiberType hA hn he)) (recoveredFiberBeta hA hn he hinj)

/-- The original domain is a source judgmental retract of its predicate representation. -/
def reverseForward : Equal (Ω := Ω) (comp (reverseMap Γ A n e) (forwardMap Γ A n e))
    (identitySub (extend Γ A)) := by
  have hc := finiteType hn
  have ha := hA.substitute hc.weaken
  have hb := indexedBodyType hA hn he
  have hf := indexedFiberType hA hn he
  have hh := normalBodyType hA hn he
  have hg := originalGraphSection hA hn he
  have hi := encode hc hf
  have hr := decodedRecoverySub hc hf (indexedFiberWitness hA hn he hinj).2
  have hfo := fiberToOriginalSub hA hn he
  have step1 := Sub.cancelMiddle (hfo.comp hr) (hc.unpack hh) (hc.pack hh)
    (hi.comp ((ha.pack hb).comp hg)) (hc.beta hh)
  have step2 := Sub.cancelMiddle hfo hr hi ((ha.pack hb).comp hg) (recoveryEncode hA hn he hinj)
  have hl := hc.weaken.lift hA
  have step3 := (Equal.comp (hl.assoc hb.weaken (ha.unpack hb)).symmetric (.reflexive _)).transitive
    (Sub.cancelMiddle (hl.comp hb.weaken) (ha.unpack hb) (ha.pack hb) hg (ha.beta hb))
  exact step1.transitive (step2.transitive (step3.transitive (originalGraphRetraction hA hn he)))

/-- The forward map retains the original finite index, beyond merely preserving Γ. -/
def forwardIndexSub : Equal (Ω := Ω)
    (comp (weaken (indexContext Γ n) (normalBody Γ A n e))
      (comp (unpack (Finite.Syntax.fiber n) (normalBody Γ A n e)) (forwardMap Γ A n e)))
    (graphBase Γ A (Finite.Syntax.fiber n) e) := by
  have hc := finiteType hn
  have ha := hA.substitute hc.weaken
  have hb := indexedBodyType hA hn he
  have hf := indexedFiberType hA hn he
  have hh := normalBodyType hA hn he
  have hg := originalGraphSection hA hn he
  have hi := encode hc hf
  have hp := ha.pack hb
  have hinner := hi.comp (hp.comp hg)
  have cancel := Sub.cancelMiddle hh.weaken (hc.unpack hh) (hc.pack hh) hinner (hc.beta hh)
  have throughGraph := Sub.overComp hf.weaken hp hg (ha.packOver hb) (originalGraphIndex hA hn he)
  have throughIntro := Sub.overComp hh.weaken hi (hp.comp hg) (encodeOver hc hf) throughGraph
  exact (hh.weaken.assoc (hc.unpack hh) (hc.pack hh |>.comp hinner)).symmetric.transitive
    (cancel.transitive throughIntro)

def forwardIndex : Equal (Ω := Ω)
    (firstValue Γ (Finite.Syntax.fiber n) (normalBody Γ A n e) (forwardMap Γ A n e)) e :=
  (Equal.subTm (.reflexive _) (forwardIndexSub hA hn he)).transitive ((finiteType hn).variablePair hA.weaken he)

abbrev recoveredContext (Γ A n e : Expression V) :=
  comp (unpack (indexedDomain Γ A n) (indexedBody Γ A n e))
    (comp (recoverSub Γ A n e) (unpack (Finite.Syntax.fiber n) (normalBody Γ A n e)))
abbrev recoveredDomainContext (Γ A n e : Expression V) :=
  comp (weaken (extend (indexContext Γ n) (indexedDomain Γ A n)) (indexedBody Γ A n e))
    (recoveredContext Γ A n e)
abbrev recoveredIndexPath (Γ A n e : Expression V) :=
  subTm (generic (extend (indexContext Γ n) (indexedDomain Γ A n)) (indexedBody Γ A n e))
    (recoveredContext Γ A n e)
abbrev normalIndex (Γ A n e : Expression V) :=
  subTm (generic Γ (Finite.Syntax.fiber n))
    (comp (weaken (indexContext Γ n) (normalBody Γ A n e))
      (unpack (Finite.Syntax.fiber n) (normalBody Γ A n e)))

/-- The recovered fiber retains a source path from its image index to the original index. -/
def recoveredIndexPathTerm : Tm (Ω := Ω) (extend Γ (normalDomain Γ A n e))
    (identity (subTy (Finite.Syntax.fiber n) (weaken Γ (normalDomain Γ A n e)))
      (subTm e (reverseMap Γ A n e)) (normalIndex Γ A n e)) (recoveredIndexPath Γ A n e) := by
  have hc := finiteType hn
  have ha := hA.substitute hc.weaken
  have hb := indexedBodyType hA hn he
  have hf := indexedFiberType hA hn he
  have hh := normalBodyType hA hn he
  have hr := decodedRecoverySub hc hf (indexedFiberWitness hA hn he hinj).2
  have hu := hc.unpack hh
  have hv := ha.unpack hb
  have hk := hv.comp (hr.comp hu)
  have hs := hb.weaken.comp hk
  have hl := hc.weaken.lift hA
  have hrExpanded := ((fiberToOriginalSub hA hn he).assoc hr hu).transitive
    ((hl.assoc (hb.weaken.comp hv) (hr.comp hu)).transitive
      (Equal.comp (.reflexive _) (hb.weaken.assoc hv (hr.comp hu))))
  have hindex := (ha.weaken.assoc hb.weaken hk).symmetric.transitive
    (Sub.overComp (ha.weaken.comp hb.weaken) hv (hr.comp hu) (ha.unpackOver hb)
      ((hf.weaken.assoc hr hu).symmetric.transitive
        (Equal.comp (decodedRecoveryProjection hc hf (indexedFiberWitness hA hn he hinj).2) (.reflexive _))))
  have hbase := (hc.weaken.assoc hh.weaken hu).symmetric.transitive (hc.unpackOver hh)
  have hcarrier := ((hc.substitute hc.weaken).subComp ha.weaken hs).transitive
    ((Equal.subTy (.reflexive _) hindex).transitive
      ((hc.subComp hc.weaken (hh.weaken.comp hu)).transitive (Equal.subTy (.reflexive _) hbase)))
  have hleft := (he.subComp hl hs).transitive (Equal.subTm (.reflexive _) hrExpanded.symmetric)
  have hright := (hc.generic.subComp ha.weaken hs).transitive (Equal.subTm (.reflexive _) hindex)
  have her := pulledMapType hA hc he hc.weaken
  have hi := hc.generic.substitute ha.weaken
  have hbody := (hb.subComp hb.weaken hk).transitive
    ((Equal.subTy (indexedBodyEqGraphBody (A := A) (e := e) hn) (.reflexive _)).transitive
      ((her.identitySub hi hs).transitive (Equal.identity hcarrier hleft hright)))
  exact (hb.generic.substitute hk).convert hbody

/-- The other inverse is a typed identity term; no judgmental truncation eta is assumed. -/
def forwardReversePath : Σ q, Tm (Ω := Ω) (extend Γ (normalDomain Γ A n e))
    (identity (subTy (normalDomain Γ A n e) (weaken Γ (normalDomain Γ A n e)))
      (subTm (generic Γ (normalDomain Γ A n e)) (comp (forwardMap Γ A n e) (reverseMap Γ A n e)))
      (generic Γ (normalDomain Γ A n e))) q := by
  have hc := finiteType hn
  have hh := normalBodyType hA hn he
  have hN := normalDomainType hA hn he
  have hf := forwardMapSub hA hn he
  have hr := reverseMapSub hA hn he hinj
  have hu := hc.unpack hh
  have firstSub := hh.weaken.comp (hu.comp hf)
  have mapComp := (hh.weaken.assoc (hu.comp hf) hr).transitive
    (Equal.comp (.reflexive _) (hu.assoc hf hr))
  have firstComp := ((hc.generic.subComp firstSub hr).transitive
    (Equal.subTm (.reflexive _) mapComp)).symmetric.transitive
      (Equal.subTm (forwardIndex hA hn he) (.reflexive _))
  have firstId := Equal.subTm (.reflexive (generic Γ (Finite.Syntax.fiber n)))
    (Equal.comp (.reflexive (weaken (indexContext Γ n) (normalBody Γ A n e))) hu.idRight)
  have hp := (recoveredIndexPathTerm hA hn he hinj).convert
    (Equal.identity (.reflexive _) firstComp.symmetric firstId.symmetric)
  have over := Sub.overComp hN.weaken hf hr (forwardMapOver hA hn he) (reverseMapOver hA hn he hinj)
  have hprop := propositionSub (decodedProposition hc (indexedFiberType hA hn he)) (hN.weaken.lift hc)
  have path := propFiberPathOver hc hh hN.weaken (hf.comp hr) hN.identitySub over hN.weaken.idRight hp
    (propositionOpen hprop)
  exact ⟨path.1, path.2.convert (Equal.identity (.reflexive _) (.reflexive _) hN.generic.subId)⟩

end SquareKit.Internal.DependentJudgments.Finite.Fiber.Normalization
