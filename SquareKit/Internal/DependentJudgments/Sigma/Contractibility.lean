import SquareKit.Internal.DependentJudgments.PathGroupoidSource
import SquareKit.Internal.DependentJudgments.Sigma.Singleton
import SquareKit.Internal.DependentJudgments.Sigma.InjectiveFiber

/-! Contractible identity families in the Sigma source, retaining the underlying
contextual derivations and their exact chosen terms. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.Contractibility
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Sigma.Judgment V)}
variable {Γ A x y p q k : Sigma.Expression V}

private def fromContextual (r : Rule Contextual.signature)
    (d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Sigma.Expression V)
    (hs : ∀ i, Derivation Sigma.theory Ω (((r.inl Sigma.extraSignature).premise i).subst ρ)) :
    Derivation Sigma.theory Ω ((r.inl Sigma.extraSignature).conclusion.subst ρ) := by
  have retained : Derivation Sigma.theory (List.ofFn (r.inl Sigma.extraSignature).premise)
      (r.inl Sigma.extraSignature).conclusion := by
    simpa only [Rule.inl, List.map_ofFn, Function.comp_def] using Sigma.retain d
  exact Derivation.instantiateRule retained ρ hs

abbrev chosenPath (Γ A x y k : Sigma.Expression V) : Sigma.Expression V :=
  ((Contextual.PathGroupoid.chosenPath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)).inl Sigma.extraSignature).subst ![Γ,A,x,y,k]
abbrev pathContraction (Γ A x y p k : Sigma.Expression V) : Sigma.Expression V :=
  ((Contextual.PathGroupoid.pathContraction (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)).inl Sigma.extraSignature).subst ![Γ,A,x,y,p,k]

def chosenPathTyped (hx : Sigma.Tm (Ω := Ω) Γ A x)
    (hk : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.pathFamily Γ A x) k)
    (hy : Sigma.Tm (Ω := Ω) Γ A y) :
    Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) (chosenPath Γ A x y k) := by
  let r : Rule Contextual.signature := {
    parameterCount := 5, hypotheses := 3,
    premise := ![Contextual.term (.var 0) (.var 1) (.var 2),
      Contextual.term (Contextual.extend (.var 0) (.var 1)) (Contextual.pathFamily (.var 0) (.var 1) (.var 2)) (.var 4),
      Contextual.term (.var 0) (.var 1) (.var 3)],
    conclusion := Contextual.term (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 3))
      (Contextual.PathGroupoid.chosenPath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) }
  have d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.PathGroupoid.chosenPathTyped (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))
  have h := fromContextual (Ω := Ω) r d ![Γ,A,x,y,k]
    (Fin.cases (by convert hx using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hk using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)))
        (Fin.cases (by convert hy using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl) (fun i => nomatch i))))
  convert h using 1
  change Atom.pred _ _ = Atom.pred _ _
  congr 1
  funext j
  fin_cases j
  · rfl
  · change FinitaryTerm.node _ _ = FinitaryTerm.node _ _
    congr 1
    funext i
    fin_cases i <;> rfl
  · rfl

def pathContractionTyped (hx : Sigma.Tm (Ω := Ω) Γ A x)
    (hk : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.pathFamily Γ A x) k)
    (hy : Sigma.Tm (Ω := Ω) Γ A y) (hp : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) p) :
    Sigma.Tm (Ω := Ω) Γ (Sigma.identity (Sigma.identity A x y) (chosenPath Γ A x y k) p)
      (pathContraction Γ A x y p k) := by
  let r : Rule Contextual.signature := {
    parameterCount := 6, hypotheses := 4,
    premise := ![Contextual.term (.var 0) (.var 1) (.var 2),
      Contextual.term (Contextual.extend (.var 0) (.var 1)) (Contextual.pathFamily (.var 0) (.var 1) (.var 2)) (.var 5),
      Contextual.term (.var 0) (.var 1) (.var 3),
      Contextual.term (.var 0) (Contextual.identity (.var 1) (.var 2) (.var 3)) (.var 4)],
    conclusion := Contextual.term (.var 0)
      (Contextual.identity (Contextual.identity (.var 1) (.var 2) (.var 3))
        (Contextual.PathGroupoid.chosenPath (.var 0) (.var 1) (.var 2) (.var 3) (.var 5)) (.var 4))
      (Contextual.PathGroupoid.pathContraction (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) }
  have d : Derivation Contextual.theory (List.ofFn r.premise) r.conclusion :=
    Contextual.PathGroupoid.pathContractionTyped (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩))
      (.hypothesis (List.mem_ofFn.mpr ⟨3,rfl⟩))
  have h := fromContextual (Ω := Ω) r d ![Γ,A,x,y,p,k]
    (Fin.cases (by convert hx using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
      (Fin.cases (by convert hk using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)))
        (Fin.cases (by convert hy using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> rfl)
          (Fin.cases (by convert hp using 1; change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))) (fun i => nomatch i)))))
  convert h using 1
  change Atom.pred _ _ = Atom.pred _ _
  congr 1
  funext j
  fin_cases j <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))

abbrev pathUniqueness (Γ A x y p q k : Sigma.Expression V) :=
  Sigma.concat Γ (Sigma.identity A x y) p (chosenPath Γ A x y k) q
    (InjectiveFiber.reverse Γ (Sigma.identity A x y) (chosenPath Γ A x y k) p (pathContraction Γ A x y p k))
    (pathContraction Γ A x y q k)

def pathUniquenessTyped (hx : Sigma.Tm (Ω := Ω) Γ A x)
    (hk : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.pathFamily Γ A x) k)
    (hy : Sigma.Tm (Ω := Ω) Γ A y) (hp : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) p)
    (hq : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) q) :
    Sigma.Tm (Ω := Ω) Γ (Sigma.identity (Sigma.identity A x y) p q) (pathUniqueness Γ A x y p q k) :=
  Sigma.Tm.concat hp (chosenPathTyped hx hk hy) hq
    (InjectiveFiber.reverseTerm (chosenPathTyped hx hk hy) hp (pathContractionTyped hx hk hy hp))
    (pathContractionTyped hx hk hy hq)

abbrev contractionFromPairwise (Γ A x d : Sigma.Expression V) :=
  Sigma.pairwiseApply Γ A (Sigma.weaken Γ A) (Sigma.subTm x (Sigma.weaken Γ A)) (Sigma.generic Γ A) d

/-- Fixing the first point of a uniform proposition witness gives an open contraction. -/
def contractionFromPairwiseTyped {d : Sigma.Expression V} (hx : Sigma.Tm (Ω := Ω) Γ A x)
    (hd : Sigma.Tm (Ω := Ω) (Sigma.pairwiseContext Γ A) (Sigma.pairwiseBody Γ A) d) :
    Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.pathFamily Γ A x) (contractionFromPairwise Γ A x d) :=
  Sigma.Tm.pairwiseApply hx.family hx.family.weaken (hx.substitute hx.family.weaken) hx.family.generic hd

/-- A proposition witness supplies contraction data for each actual identity family. -/
def identityContraction {d : Sigma.Expression V} (hx : Sigma.Tm (Ω := Ω) Γ A x)
    (hd : Sigma.Tm (Ω := Ω) (Sigma.pairwiseContext Γ A) (Sigma.pairwiseBody Γ A) d)
    (hy : Sigma.Tm (Ω := Ω) Γ A y) (hp : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) p) :
    Sigma.Tm (Ω := Ω) Γ
      (Sigma.identity (Sigma.identity A x y) (chosenPath Γ A x y (contractionFromPairwise Γ A x d)) p)
      (pathContraction Γ A x y p (contractionFromPairwise Γ A x d)) :=
  pathContractionTyped hx (contractionFromPairwiseTyped hx hd) hy hp

/-- Proposition families have proposition-valued identity families, with an explicit source path. -/
def identityUniqueness {d : Sigma.Expression V} (hx : Sigma.Tm (Ω := Ω) Γ A x)
    (hd : Sigma.Tm (Ω := Ω) (Sigma.pairwiseContext Γ A) (Sigma.pairwiseBody Γ A) d)
    (hy : Sigma.Tm (Ω := Ω) Γ A y) (hp : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) p)
    (hq : Sigma.Tm (Ω := Ω) Γ (Sigma.identity A x y) q) :
    Sigma.Tm (Ω := Ω) Γ (Sigma.identity (Sigma.identity A x y) p q)
      (pathUniqueness Γ A x y p q (contractionFromPairwise Γ A x d)) :=
  pathUniquenessTyped hx (contractionFromPairwiseTyped hx hd) hy hp hq

end SquareKit.Internal.DependentJudgments.Sigma.Contractibility
