import SquareKit.Internal.DependentJudgments.Sigma.FiberSquare
import SquareKit.Internal.DependentJudgments.Sigma.InjectiveFiber

/-! Substitution of ordinary maps and the first projection of a dependent pair. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.MapReindexing
open GuardedTheory FiberSquare
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ Θ A B C F P u l e x y t σ τ : Expression V}
local notation "SEqual" => Reindexing.Equal (Ω := Ω)
private def fromContextual (r : Rule Contextual.signature)
    (d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Sigma.Expression V)
    (hs : ∀ i, Derivation Sigma.theory Ω (((r.inl Sigma.extraSignature).premise i).subst ρ)) :
    Derivation Sigma.theory Ω ((r.inl Sigma.extraSignature).conclusion.subst ρ) := by
  have retained : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise)
      (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain d
  exact Derivation.instantiateRule retained ρ hs


def reflSub (ht : Tm (Ω := Ω) Γ A t) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Equal (Ω := Ω) (subTm (reflexivity A t) σ) (reflexivity (subTy A σ) (subTm t σ)) := by
  let r : Rule Contextual.signature := {
    parameterCount := 5, hypotheses := 2,
    premise := ![Contextual.term (.var 0) (.var 1) (.var 2), Contextual.substitution (.var 3) (.var 0) (.var 4)],
    conclusion := .eq (Contextual.subTm (Contextual.reflexivity (.var 1) (.var 2)) (.var 4))
      (Contextual.reflexivity (Contextual.subTy (.var 1) (.var 4)) (Contextual.subTm (.var 2) (.var 4))) }
  have d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.Tm.reflSub (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
  have h := fromContextual (Ω := Ω) r d ![Γ,A,t,Δ,σ]
    (Fin.cases (by convert ht using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl) (Fin.cases (by convert hs using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl) (fun i => nomatch i)))
  convert h using 1
  change Atom.eq _ _ = Atom.eq _ _
  congr 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext j; fin_cases j))

def eqRefl {A' t' : Expression V} (hA : Equal (Ω := Ω) A A') (ht : Equal (Ω := Ω) t t') :
    Equal (Ω := Ω) (reflexivity A t) (reflexivity A' t') :=
  Derivation.congruence (T := Sigma.theory) (.inl (.inr .reflexivity))
    (Fin.cases hA (Fin.cases ht (fun i => nomatch i)))

def applyTyped (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e) (hx : Tm (Ω := Ω) Γ A x) :
    Tm (Ω := Ω) Γ B (ordinaryApply Γ A x e) :=
  (he.substitute hx.section).convert (hB.weakenSection hx)

def applyPulled (hA : Ty (Ω := Ω) Γ A)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hs : Sub (Ω := Ω) Δ Γ σ) (ha : Tm (Ω := Ω) Δ (subTy A σ) y) :
    Equal (Ω := Ω)
      (ordinaryApply Δ (subTy A σ) y (subTm e (lift Δ A σ)))
      (InjectiveFiber.applyAt A e σ y) :=
  (he.subComp (InjectiveFiber.liftSub hA hs) ha.section).transitive
    (Equal.subTm (.reflexive _) (InjectiveFiber.liftSection hA hs ha))

def applySub (hP : Ty (Ω := Ω) Γ P)
    (hl : Tm (Ω := Ω) (extend Γ P) (subTy F (weaken Γ P)) l)
    (hu : Tm (Ω := Ω) Γ P u) (hs : Sub (Ω := Ω) Δ Γ σ) :
    Equal (Ω := Ω) (subTm (ordinaryApply Γ P u l) σ) (InjectiveFiber.applyAt P l σ (subTm u σ)) :=
  (hl.subComp hu.section hs).transitive
    (Equal.subTm (.reflexive _) ((hP.pairComp hP.context.identity (hu.convert hP.subId.symmetric) hs).transitive
      (Equal.pairSub (.reflexive _) hs.idLeft (.reflexive _))))

private def sComp {s s' t t' : Expression V} (hs : SEqual s s') (ht : SEqual t t') :
    SEqual (comp s t) (comp s' t') :=
  Derivation.congruence (T := Reindexing.theory) (.inl (.inl .comp))
    (Fin.cases hs (Fin.cases ht (fun i => nomatch i)))
/-- Stability is needed precisely to commute unpack with the lifted base substitution. -/
def firstBodySub (hA : Ty (Ω := Ω) Γ A) (hF : Ty (Ω := Ω) (extend Γ A) F) (hs : Sub (Ω := Ω) Δ Γ σ) :
    SEqual (subTm (firstBody Γ A F) (lift Δ (sigma A F) σ))
      (firstBody Δ (subTy A σ) (subTy F (lift Δ A σ))) := by
  have hAs := hA.substitute hs
  have hla := InjectiveFiber.liftSub hA hs
  have hFs := hF.substitute hla
  have hls := InjectiveFiber.liftSub (hA.sigma hF) hs
  have hlf := InjectiveFiber.liftSub hF hla
  have hup := hAs.unpack hFs
  have weakenLift := hF.weakenPair (hla.comp hFs.weaken) (hFs.generic.convert (hF.subComp hla hFs.weaken))
  have genericLift := hA.variablePair (hs.comp hAs.weaken) (hAs.generic.convert (hA.subComp hs hAs.weaken))
  have subEq : SEqual (comp (firstSub Γ A F) (lift Δ (sigma A F) σ))
      (comp (lift Δ A σ) (firstSub Δ (subTy A σ) (subTy F (lift Δ A σ)))) :=
    (Reindexing.retain (hF.weaken.assoc (hA.unpack hF) hls)).transitive
      ((sComp (.reflexive _) (Reindexing.Ty.unpackSub (Reindexing.retain hA) (Reindexing.retain hF) (Reindexing.retain hs))).transitive
        ((Reindexing.retain (hF.weaken.assoc hlf hup)).symmetric.transitive
          ((sComp (Reindexing.retain weakenLift) (.reflexive _)).transitive
            (Reindexing.retain (hla.assoc hFs.weaken hup)))))
  exact (Reindexing.retain (hA.generic.subComp (firstSubTyped hA hF) hls)).transitive
    ((Reindexing.Equal.subTm (.reflexive _) subEq).transitive
      ((Reindexing.retain (hA.generic.subComp hla (firstSubTyped hAs hFs))).symmetric.transitive
        (Reindexing.Equal.subTm (Reindexing.retain genericLift) (.reflexive _))))

end SquareKit.Internal.DependentJudgments.Sigma.MapReindexing
