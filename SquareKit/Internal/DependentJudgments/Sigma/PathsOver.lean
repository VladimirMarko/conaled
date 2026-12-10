import SquareKit.Internal.DependentJudgments.Sigma.PairPaths
import SquareKit.Internal.DependentJudgments.Sigma.ReindexAuthoring

/-! Paths between values read from Sigma substitutions over a common base. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.PathsOver
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Sigma.Judgment V)}
local notation "Ty" => Sigma.Reindexing.Ty (Ω := Ω)
local notation "Tm" => Sigma.Reindexing.Tm (Ω := Ω)
local notation "Sub" => Sigma.Reindexing.Sub (Ω := Ω)
local notation "Equal" => Sigma.Reindexing.Equal (Ω := Ω)
local notation "Ctx" => Sigma.Reindexing.Ctx (Ω := Ω)
variable {Γ Δ Θ Ξ A B C S ρ σ τ υ x y z t u d : Sigma.Expression V}

private def fromBase {prem : List (Sigma.Judgment V)} {out : Sigma.Judgment V}
    (proof : Derivation Sigma.theory prem out)
    (h : ∀ p ∈ prem, Derivation Sigma.Reindexing.theory Ω p) : Derivation Sigma.Reindexing.theory Ω out :=
  (Sigma.Reindexing.retain proof).cut h

private def unary {a b : Sigma.Judgment V} (proof : Derivation Sigma.theory [a] b)
    (ha : Derivation Sigma.Reindexing.theory Ω a) : Derivation Sigma.Reindexing.theory Ω b :=
  fromBase proof (by intro p hp; simpa using (List.mem_singleton.mp hp ▸ ha))

private def binary {a b c : Sigma.Judgment V} (proof : Derivation Sigma.theory [a,b] c)
    (ha : Derivation Sigma.Reindexing.theory Ω a) (hb : Derivation Sigma.Reindexing.theory Ω b) : Derivation Sigma.Reindexing.theory Ω c :=
  fromBase proof (by
    classical
    intro p hp
    by_cases haeq : p = a
    · subst p; exact ha
    have last : p = b := by simpa [haeq] using hp
    subst p; exact hb)

private def ternary {a b c d : Sigma.Judgment V} (proof : Derivation Sigma.theory [a,b,c] d)
    (ha : Derivation Sigma.Reindexing.theory Ω a) (hb : Derivation Sigma.Reindexing.theory Ω b)
    (hc : Derivation Sigma.Reindexing.theory Ω c) : Derivation Sigma.Reindexing.theory Ω d :=
  fromBase proof (by
    classical
    intro p hp
    by_cases haeq : p = a
    · subst p; exact ha
    by_cases hbeq : p = b
    · subst p; exact hb
    have last : p = c := by simpa [haeq, hbeq] using hp
    subst p; exact hc)

private def quaternary {a b c d e : Sigma.Judgment V} (proof : Derivation Sigma.theory [a,b,c,d] e)
    (ha : Derivation Sigma.Reindexing.theory Ω a) (hb : Derivation Sigma.Reindexing.theory Ω b)
    (hc : Derivation Sigma.Reindexing.theory Ω c) (hd : Derivation Sigma.Reindexing.theory Ω d) : Derivation Sigma.Reindexing.theory Ω e :=
  fromBase proof (by
    classical
    intro p hp
    by_cases haeq : p = a
    · subst p; exact ha
    by_cases hbeq : p = b
    · subst p; exact hb
    by_cases hceq : p = c
    · subst p; exact hc
    have last : p = d := by simpa [haeq, hbeq, hceq] using hp
    subst p; exact hd)

private def sixth {a b c d e f g : Sigma.Judgment V} (proof : Derivation Sigma.theory [a,b,c,d,e,f] g)
    (ha : Derivation Sigma.Reindexing.theory Ω a) (hb : Derivation Sigma.Reindexing.theory Ω b)
    (hc : Derivation Sigma.Reindexing.theory Ω c) (hd : Derivation Sigma.Reindexing.theory Ω d)
    (he : Derivation Sigma.Reindexing.theory Ω e) (hf : Derivation Sigma.Reindexing.theory Ω f) : Derivation Sigma.Reindexing.theory Ω g :=
  fromBase proof (by
    classical
    intro p hp
    by_cases haeq : p = a
    · subst p; exact ha
    by_cases hbeq : p = b
    · subst p; exact hb
    by_cases hceq : p = c
    · subst p; exact hc
    by_cases hdeq : p = d
    · subst p; exact hd
    by_cases heeq : p = e
    · subst p; exact he
    have last : p = f := by simpa [haeq, hbeq, hceq, hdeq, heeq] using hp
    subst p; exact hf)

private def Ty.context (hA : Ty Γ A) : Ctx Γ :=
  unary (Sigma.Ty.context (.hypothesis List.mem_cons_self)) hA
private def Ctx.identity (hΓ : Ctx Γ) : Sub Γ Γ (identitySub Γ) :=
  unary (Sigma.Ctx.identity (.hypothesis List.mem_cons_self)) hΓ
private def Ty.subId (hA : Ty Γ A) : Equal (subTy A (identitySub Γ)) A :=
  unary (Sigma.Ty.subId (.hypothesis List.mem_cons_self)) hA
private def Tm.subId (ht : Tm Γ A t) : Equal (subTm t (identitySub Γ)) t :=
  unary (Sigma.Tm.subId (.hypothesis List.mem_cons_self)) ht
private def Sub.idRight (hs : Sub Δ Γ σ) : Equal (comp σ (identitySub Δ)) σ :=
  unary (Sigma.Sub.idRight (.hypothesis List.mem_cons_self)) hs
private def Sub.idLeft (hs : Sub Δ Γ σ) : Equal (comp (identitySub Γ) σ) σ :=
  unary (Sigma.Sub.idLeft (.hypothesis List.mem_cons_self)) hs
private def Sub.assoc (hs : Sub Δ Γ σ) (ht : Sub Θ Δ τ) (hu : Sub Ξ Θ υ) :
    Equal (comp (comp σ τ) υ) (comp σ (comp τ υ)) :=
  ternary (Sigma.Sub.assoc (.hypothesis List.mem_cons_self)
    (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)) (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hs ht hu
private def Ty.weakenPair (hA : Ty Γ A) (hs : Sub Δ Γ σ) (ht : Tm Δ (subTy A σ) t) :
    Equal (comp (weaken Γ A) (pairSub A σ t)) σ :=
  ternary (Sigma.Ty.weakenPair (.hypothesis List.mem_cons_self)
    (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)) (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hA hs ht
private def Ty.variablePair (hA : Ty Γ A) (hs : Sub Δ Γ σ) (ht : Tm Δ (subTy A σ) t) :
    Equal (subTm (generic Γ A) (pairSub A σ t)) t :=
  ternary (Sigma.Ty.variablePair (.hypothesis List.mem_cons_self)
    (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)) (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) hA hs ht
private def Ty.pairEta (hA : Ty Γ A) (hs : Sub Δ (extend Γ A) σ) :
    Equal (pairSub A (comp (weaken Γ A) σ) (subTm (generic Γ A) σ)) σ :=
  binary (Sigma.Ty.pairEta (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self))) hA hs
private def Ty.pairComp (hA : Ty Γ A) (hs : Sub Δ Γ σ)
    (ht : Tm Δ (subTy A σ) t) (hu : Sub Θ Δ τ) :
    Equal (comp (pairSub A σ t) τ) (pairSub A (comp σ τ) (subTm t τ)) :=
  quaternary (Sigma.Ty.pairComp (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self))
    (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))) hA hs ht hu
private def Tm.section (ht : Tm Γ A t) : Sub Γ (extend Γ A) (sectionSub Γ A t) :=
  unary (Sigma.Tm.section (.hypothesis List.mem_cons_self)) ht
private def Ty.unpackOver (hA : Ty Γ A) (hB : Ty (extend Γ A) B) :
    Equal (comp (comp (weaken Γ A) (weaken (extend Γ A) B)) (unpack A B))
      (weaken Γ (sigma A B)) :=
  binary (Sigma.Ty.unpackOver (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self))) hA hB
private def Equal.comp (h : Equal σ τ) (k : Equal t u) : Equal (comp σ t) (comp τ u) :=
  binary (Sigma.Equal.comp (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self))) h k
private def Equal.subTy (h : Equal A B) (k : Equal σ τ) : Equal (subTy A σ) (subTy B τ) :=
  binary (Sigma.Equal.subTy (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self))) h k
private def Equal.subTm (h : Equal t u) (k : Equal σ τ) : Equal (subTm t σ) (subTm u τ) :=
  binary (Sigma.Equal.subTm (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self))) h k
private def Equal.identity (h : Equal A B) (k : Equal x y) (l : Equal t u) :
    Equal (identity A x t) (identity B y u) :=
  ternary (Sigma.Equal.identity (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)) (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) h k l
private def Equal.pairSub (h : Equal A B) (k : Equal σ τ) (l : Equal t u) :
    Equal (pairSub A σ t) (pairSub B τ u) :=
  ternary (Sigma.Equal.pairSub (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self)) (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) h k l

private def propFiberPath (hA : Ty Γ A) (hB : Ty (extend Γ A) B)
    (hz : Tm Γ (sigma A B) x) (hw : Tm Γ (sigma A B) y)
    (hp : Tm Γ (identity A (sigmaFirst Γ A B x) (sigmaFirst Γ A B y)) t)
    (hd : Tm (pairwiseContext (extend Γ A) B) (pairwiseBody (extend Γ A) B) d) :
    Tm Γ (identity (sigma A B) x y) (Sigma.propFiberPath Γ A B x y t d) :=
  sixth (Sigma.Tm.propFiberPath (.hypothesis List.mem_cons_self) (.hypothesis (List.mem_cons_of_mem _ List.mem_cons_self))
    (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))) (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))) (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
    (.hypothesis (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))) hA hB hz hw hp hd

abbrev readValue (Γ S s : Sigma.Expression V) := subTm (generic Γ S) s
abbrev firstValue (Γ A B s : Sigma.Expression V) :=
  subTm (generic Γ A) (comp (weaken (extend Γ A) B) (comp (unpack A B) s))

def readOver (hS : Ty Γ S) (_hρ : Sub Δ Γ ρ) (hs : Sub Δ (extend Γ S) σ)
    (hov : Equal (comp (weaken Γ S) σ) ρ) : Tm Δ (subTy S ρ) (readValue Γ S σ) :=
  (Sigma.Reindexing.Tm.substitute (Sigma.Reindexing.Ty.generic hS) hs).convert
    ((Sigma.Reindexing.Ty.subComp hS (Sigma.Reindexing.Ty.weaken hS) hs).transitive (Equal.subTy (.reflexive _) hov))

private def liftPair (hA : Ty Γ A) (hs : Sub Δ Γ σ) (ht : Sub Θ Δ τ)
    (hx : Tm Θ (subTy (subTy A σ) τ) x) :
    Equal (comp (Sigma.lift Δ A σ) (pairSub (subTy A σ) τ x))
      (pairSub A (comp σ τ) x) := by
  have hAr := Sigma.Reindexing.Ty.substitute hA hs
  have hp := Sigma.Reindexing.Sub.pair hAr ht hx
  have hbase := Sigma.Reindexing.Sub.comp hs (Sigma.Reindexing.Ty.weaken hAr)
  have hg := (Sigma.Reindexing.Ty.generic hAr).convert (Sigma.Reindexing.Ty.subComp hA hs (Sigma.Reindexing.Ty.weaken hAr))
  have first := Ty.pairComp hA hbase hg hp
  have base := (Sub.assoc hs (Sigma.Reindexing.Ty.weaken hAr) hp).transitive
    (Equal.comp (.reflexive _) (Ty.weakenPair hAr ht hx))
  exact first.transitive (Equal.pairSub (.reflexive _) base (Ty.variablePair hAr ht hx))

private def readFactor (hS : Ty Γ S) (hρ : Sub Δ Γ ρ) (hs : Sub Δ (extend Γ S) σ)
    (hov : Equal (comp (weaken Γ S) σ) ρ) :
    Equal (comp (Sigma.lift Δ S ρ) (sectionSub Δ (subTy S ρ) (readValue Γ S σ))) σ := by
  have hr := readOver hS hρ hs hov
  have hSr := Sigma.Reindexing.Ty.substitute hS hρ
  have hid := Ctx.identity (Ty.context hSr)
  have base := liftPair hS hρ hid (hr.convert (Ty.subId hSr).symmetric)
  exact base.transitive ((Equal.pairSub (.reflexive _) (Sub.idRight hρ) (.reflexive _)).transitive
    ((Equal.pairSub (.reflexive _) hov.symmetric (.reflexive _)).transitive (Ty.pairEta hS hs)))


private def liftOver (hA : Ty Γ A) (hs : Sub Δ Γ σ) :
    Equal (comp (weaken Γ A) (Sigma.lift Δ A σ)) (comp σ (weaken Δ (subTy A σ))) := by
  have hAr := Sigma.Reindexing.Ty.substitute hA hs
  exact Ty.weakenPair hA (Sigma.Reindexing.Sub.comp hs (Sigma.Reindexing.Ty.weaken hAr))
    ((Sigma.Reindexing.Ty.generic hAr).convert
      (Sigma.Reindexing.Ty.subComp hA hs (Sigma.Reindexing.Ty.weaken hAr)))

private def liftGeneric (hA : Ty Γ A) (hs : Sub Δ Γ σ) :
    Equal (subTm (generic Γ A) (Sigma.lift Δ A σ)) (generic Δ (subTy A σ)) := by
  have hAr := Sigma.Reindexing.Ty.substitute hA hs
  exact Ty.variablePair hA (Sigma.Reindexing.Sub.comp hs (Sigma.Reindexing.Ty.weaken hAr))
    ((Sigma.Reindexing.Ty.generic hAr).convert
      (Sigma.Reindexing.Ty.subComp hA hs (Sigma.Reindexing.Ty.weaken hAr)))

private def firstReadOver (hA : Ty Γ A) (hB : Ty (extend Γ A) B)
    (hρ : Sub Δ Γ ρ) (hs : Sub Δ (extend Γ (sigma A B)) σ)
    (hov : Equal (comp (weaken Γ (sigma A B)) σ) ρ) :
    Equal
      (sigmaFirst Δ (subTy A ρ) (subTy B (Sigma.lift Δ A ρ))
        (readValue Γ (sigma A B) σ))
      (firstValue Γ A B σ) := by
  have hS := Sigma.Reindexing.Ty.sigma hA hB
  have hAr := Sigma.Reindexing.Ty.substitute hA hρ
  have hlA := Sigma.Reindexing.Sub.lift hρ hA
  have hBr := Sigma.Reindexing.Ty.substitute hB hlA
  have hSr := Sigma.Reindexing.Ty.sigma hAr hBr
  have hsum := Sigma.Reindexing.Ty.sigmaSub hA hB hρ
  have hz := (readOver hS hρ hs hov).convert hsum
  have hzsec := Tm.section hz
  have hlS := Sigma.Reindexing.Sub.sumLift hρ hA hB
  have hbranch := Sigma.Reindexing.Sub.lift hlA hB
  have hu := Sigma.Reindexing.Ty.unpack hA hB
  have hur := Sigma.Reindexing.Ty.unpack hAr hBr
  have hX := Sigma.Reindexing.Sub.comp hur hzsec
  have hY := Sigma.Reindexing.Sub.comp (Sigma.Reindexing.Ty.weaken hBr) hX
  have factor : Equal
      (comp (Sigma.lift Δ (sigma A B) ρ)
        (sectionSub Δ (sigma (subTy A ρ) (subTy B (Sigma.lift Δ A ρ)))
          (readValue Γ (sigma A B) σ))) σ :=
    (Equal.comp (.reflexive _)
      (Equal.pairSub hsum.symmetric (.reflexive _) (.reflexive _))).transitive
        (readFactor hS hρ hs hov)
  have unpacked : Equal (comp (unpack A B) σ)
      (comp (Sigma.lift (extend Δ (subTy A ρ)) B (Sigma.lift Δ A ρ))
        (sigmaUnpackSub Δ (subTy A ρ) (subTy B (Sigma.lift Δ A ρ))
          (readValue Γ (sigma A B) σ))) :=
    (Equal.comp (.reflexive _) factor.symmetric).transitive
      ((Sub.assoc hu hlS hzsec).symmetric.transitive
        ((Equal.comp (Sigma.Reindexing.Ty.unpackSub hA hB hρ) (.reflexive _)).transitive
          (Sub.assoc hbranch hur hzsec)))
  have firstMap : Equal
      (comp (weaken (extend Γ A) B) (comp (unpack A B) σ))
      (comp (Sigma.lift Δ A ρ)
        (sigmaFirstSub Δ (subTy A ρ) (subTy B (Sigma.lift Δ A ρ))
          (readValue Γ (sigma A B) σ))) :=
    (Equal.comp (.reflexive _) unpacked).transitive
      ((Sub.assoc (Sigma.Reindexing.Ty.weaken hB) hbranch hX).symmetric.transitive
        ((Equal.comp (liftOver hB hlA) (.reflexive _)).transitive
          (Sub.assoc hlA (Sigma.Reindexing.Ty.weaken hBr) hX)))
  have coordinate := (Equal.subTm (.reflexive (generic Γ A)) firstMap).transitive
    ((Sigma.Reindexing.Tm.subComp (Sigma.Reindexing.Ty.generic hA) hlA hY).symmetric.transitive
      (Equal.subTm (liftGeneric hA hρ) (.reflexive _)))
  exact coordinate.symmetric


abbrev pathOverExpression (Γ Δ A B ρ σ τ p d : Sigma.Expression V) :=
  Sigma.propFiberPath Δ (subTy A ρ) (subTy B (Sigma.lift Δ A ρ))
    (readValue Γ (sigma A B) σ) (readValue Γ (sigma A B) τ) p d

/-- A first-coordinate path determines a Sigma path when the pulled fibers are propositions. -/
def propFiberPathOver {p : Sigma.Expression V}
    (hA : Ty Γ A) (hB : Ty (extend Γ A) B) (hρ : Sub Δ Γ ρ)
    (hs : Sub Δ (extend Γ (sigma A B)) σ) (ht : Sub Δ (extend Γ (sigma A B)) τ)
    (hsOver : Equal (comp (weaken Γ (sigma A B)) σ) ρ)
    (htOver : Equal (comp (weaken Γ (sigma A B)) τ) ρ)
    (hp : Tm Δ (identity (subTy A ρ) (firstValue Γ A B σ) (firstValue Γ A B τ)) p)
    (hprop : Tm
      (pairwiseContext (extend Δ (subTy A ρ)) (subTy B (Sigma.lift Δ A ρ)))
      (pairwiseBody (extend Δ (subTy A ρ)) (subTy B (Sigma.lift Δ A ρ))) d) :
    Tm Δ (identity (subTy (sigma A B) ρ)
      (readValue Γ (sigma A B) σ) (readValue Γ (sigma A B) τ))
      (pathOverExpression Γ Δ A B ρ σ τ p d) := by
  have hS := Sigma.Reindexing.Ty.sigma hA hB
  have hsum := Sigma.Reindexing.Ty.sigmaSub hA hB hρ
  have hAr := Sigma.Reindexing.Ty.substitute hA hρ
  have hBr := Sigma.Reindexing.Ty.substitute hB (Sigma.Reindexing.Sub.lift hρ hA)
  have hz := (readOver hS hρ hs hsOver).convert hsum
  have hw := (readOver hS hρ ht htOver).convert hsum
  have hp' := hp.convert (Equal.identity (.reflexive _)
    (firstReadOver hA hB hρ hs hsOver).symmetric
    (firstReadOver hA hB hρ ht htOver).symmetric)
  exact (propFiberPath hAr hBr hz hw hp' hprop).convert
    (Equal.identity hsum.symmetric (.reflexive _) (.reflexive _))


end SquareKit.Internal.DependentJudgments.Sigma.PathsOver
