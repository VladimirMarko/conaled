import SquareKit.Internal.DependentJudgments.Sigma.IdentityContraction
import SquareKit.Internal.DependentJudgments.Finite.FiberUnder
import SquareKit.Internal.DependentJudgments.Finite.Fibers
import SquareKit.Internal.DependentJudgments.Finite.FiberPathProposition

/-! Centers and source contractions for paths in finite injective fibers. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.FiberPathContraction
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory Finite.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Finite.Judgment V)}
variable {Γ A B e x y p n d : Finite.Expression V}
private abbrev liftExpr {W : Type} (q : Sigma.Expression W) : Finite.Expression W :=
  ((((((q.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private abbrev liftRule (r : Rule Sigma.signature) : Rule Finite.signature :=
  ((((((r.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private def fromSigma (r : Rule Sigma.signature)
    (d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion)
    (ρ : Fin r.parameterCount → Finite.Expression V)
    (hs : ∀ i, Derivation Finite.Fiber.theory Ω (((liftRule r).premise i).subst ρ)) :
    Derivation Finite.Fiber.theory Ω ((liftRule r).conclusion.subst ρ) := by
  have base : Derivation Finite.theory (List.ofFn (liftRule r).premise) (liftRule r).conclusion := by
    simpa only [liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using
      (((((((d.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule).inl IndexedBase.rule).inl LocalLogic.rule).inl Finite.rule)
  exact Derivation.instantiateRule (Finite.Reindexing.retain.transport base) ρ hs
local macro "norm" : tactic =>
  `(tactic| (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))))

namespace Template
open SquareKit.Internal.DependentJudgments.Sigma
private abbrev prem : Fin 6 → Sigma.Judgment (Fin 8) :=
  ![Sigma.family (.var 0) (.var 2),
    Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3),
    Sigma.term (.var 0) (.var 1) (.var 4), Sigma.term (.var 0) (.var 1) (.var 5),
    Sigma.term (.var 0) (FiberPathEncoding.imagePath (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6),
    Sigma.term (Sigma.pairwiseContext (.var 0) (FiberPathEncoding.fiber (.var 0) (.var 1) (.var 2) (.var 3) (.var 5)))
      (Sigma.pairwiseBody (.var 0) (FiberPathEncoding.fiber (.var 0) (.var 1) (.var 2) (.var 3) (.var 5))) (.var 7)]
private def data := IdentityContraction.FiberPath.data (Ω := List.ofFn prem)
  (.hypothesis (List.mem_ofFn.mpr ⟨0,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨1,rfl⟩))
  (.hypothesis (List.mem_ofFn.mpr ⟨2,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨3,rfl⟩))
  (.hypothesis (List.mem_ofFn.mpr ⟨4,rfl⟩)) (.hypothesis (List.mem_ofFn.mpr ⟨5,rfl⟩))
private abbrev P : Sigma.Expression (Fin 8) := FiberPathEncoding.source (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
private abbrev centerRule : Rule Sigma.signature := {
  parameterCount := 8, hypotheses := 6, premise := prem,
  conclusion := Sigma.term (.var 0) P data.1 }
private abbrev openRule : Rule Sigma.signature := {
  parameterCount := 8, hypotheses := 6, premise := prem,
  conclusion := Sigma.term (Sigma.extend (.var 0) P) (Sigma.pathFamily (.var 0) P data.1) data.2.2.1 }
private def centerProof : Derivation Sigma.theory (List.ofFn centerRule.premise) centerRule.conclusion := data.2.1
private def openProof : Derivation Sigma.theory (List.ofFn openRule.premise) openRule.conclusion := data.2.2.2
end Template

abbrev source (Γ A B e x y p : Finite.Expression V) :=
  (liftExpr (Sigma.FiberPathEncoding.source (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))).subst ![Γ,A,B,e,x,y,p]
abbrev center (Γ A B e x y p d : Finite.Expression V) :=
  (liftExpr Template.data.1).subst ![Γ,A,B,e,x,y,p,d]
abbrev openTerm (Γ A B e x y p d : Finite.Expression V) :=
  (liftExpr Template.data.2.2.1).subst ![Γ,A,B,e,x,y,p,d]
abbrev pathFamily (Γ P c : Finite.Expression V) :=
  Finite.Fiber.identity (Finite.Fiber.subTy P (Finite.Fiber.weaken Γ P))
    (Finite.Fiber.subTm c (Finite.Fiber.weaken Γ P)) (Finite.Fiber.generic Γ P)

abbrev fiberWitness (Γ A n e y : Finite.Expression V) :=
  openWitness Γ (fiber Γ A (Finite.Syntax.fiber n) e (Finite.FiberPathProposition.image Γ A e y))
    (witness (fiber Γ A (Finite.Syntax.fiber n) e (Finite.FiberPathProposition.image Γ A e y)))

private abbrev rawFiber (Γ A B e x y p d : Finite.Expression V) :=
  (liftExpr (Sigma.FiberPathEncoding.fiber (.var 0 : Sigma.Expression (Fin 8)) (.var 1) (.var 2) (.var 3) (.var 5))).subst ![Γ,A,B,e,x,y,p,d]
private theorem fiber_retained (Γ A B e x y p d : Finite.Expression V) :
    rawFiber Γ A B e x y p d = fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y) := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private abbrev liftAtom {W : Type} (q : Sigma.Judgment W) : Finite.Judgment W :=
  ((((((q.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private theorem pairwise_lift_subst {W : Type} (g a d : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftAtom (Sigma.term (Sigma.pairwiseContext g a) (Sigma.pairwiseBody g a) d)).subst ρ =
      Finite.Fiber.term (pairwiseContext ((liftExpr g).subst ρ) ((liftExpr a).subst ρ))
        (pairwiseBody ((liftExpr g).subst ρ) ((liftExpr a).subst ρ)) ((liftExpr d).subst ρ) := by
  norm
private theorem sixth_eq (Γ A B e x y p d : Finite.Expression V) :
    (((liftRule Template.centerRule).premise (5 : Fin 6)).subst ![Γ,A,B,e,x,y,p,d]) =
      Finite.Fiber.term (pairwiseContext Γ (fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y)))
        (pairwiseBody Γ (fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y))) d := by
  have h := pairwise_lift_subst (.var 0) (Sigma.FiberPathEncoding.fiber (.var 0) (.var 1) (.var 2) (.var 3) (.var 5)) (.var 7)
    ![Γ,A,B,e,x,y,p,d]
  change (((liftRule Template.centerRule).premise (5 : Fin 6)).subst ![Γ,A,B,e,x,y,p,d]) =
    Finite.Fiber.term (pairwiseContext Γ (rawFiber Γ A B e x y p d)) (pairwiseBody Γ (rawFiber Γ A B e x y p d)) d at h
  rw [fiber_retained] at h
  exact h

private def hypotheses (hA : Finite.Fiber.Ty (Ω := Ω) Γ A) (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A (Finite.Syntax.fiber n) e x y) p)
    (hinj : Finite.Fiber.Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e) (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    ∀ i : Fin 6, Derivation Finite.Fiber.theory Ω
      (((liftRule Template.centerRule).premise i).subst ![Γ,A,Finite.Syntax.fiber n,e,x,y,p,fiberWitness Γ A n e y]) :=
  Fin.cases (by convert finiteType hn using 1; norm)
    (Fin.cases (by convert he using 1; norm)
      (Fin.cases (by convert hx using 1; norm)
        (Fin.cases (by convert hy using 1; norm)
          (Fin.cases (by convert hp using 1; norm)
            (Fin.cases (by
              have h := propositionOpen (finiteFiberProposition hA hn he
                (Finite.FiberPathProposition.imageTyped (finiteType hn) he hy) hinj)
              exact (sixth_eq Γ A (Finite.Syntax.fiber n) e x y p (fiberWitness Γ A n e y)).symm ▸ h) (fun i => nomatch i))))))

private theorem term_lift_subst {W : Type} (g a d : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftAtom (Sigma.term g a d)).subst ρ = Finite.Fiber.term ((liftExpr g).subst ρ) ((liftExpr a).subst ρ) ((liftExpr d).subst ρ) := by
  norm
private theorem source_aritySigma :
    (Sigma.FiberPathEncoding.source (.var 0 : Sigma.Expression (Fin 7)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)).subst
      ![(.var 0 : Sigma.Expression (Fin 8)),.var 1,.var 2,.var 3,.var 4,.var 5,.var 6] = Template.P := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem source_arity (Γ A B e x y p d : Finite.Expression V) :
    (liftExpr Template.P).subst ![Γ,A,B,e,x,y,p,d] = source Γ A B e x y p := by
  rw [← source_aritySigma]
  simp only [liftExpr, Term.inl_subst, Term.subst_comp]
  change (liftExpr (Sigma.FiberPathEncoding.source (.var 0 : Sigma.Expression (Fin 7)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))).subst _ =
    (liftExpr (Sigma.FiberPathEncoding.source (.var 0 : Sigma.Expression (Fin 7)) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6))).subst _
  congr 1
  funext i
  fin_cases i <;> rfl
private theorem center_output (Γ A B e x y p d : Finite.Expression V) :
    (liftRule Template.centerRule).conclusion.subst ![Γ,A,B,e,x,y,p,d] =
      Finite.Fiber.term Γ (source Γ A B e x y p) (center Γ A B e x y p d) := by
  have h := term_lift_subst (.var 0) Template.P Template.data.1 ![Γ,A,B,e,x,y,p,d]
  change (liftRule Template.centerRule).conclusion.subst ![Γ,A,B,e,x,y,p,d] =
    Finite.Fiber.term Γ ((liftExpr Template.P).subst ![Γ,A,B,e,x,y,p,d]) (center Γ A B e x y p d) at h
  rw [source_arity] at h
  exact h
private theorem path_lift_subst {W : Type} (g a c k : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftAtom (Sigma.term (Sigma.extend g a) (Sigma.pathFamily g a c) k)).subst ρ =
      Finite.Fiber.term (Finite.Fiber.extend ((liftExpr g).subst ρ) ((liftExpr a).subst ρ))
        (pathFamily ((liftExpr g).subst ρ) ((liftExpr a).subst ρ) ((liftExpr c).subst ρ)) ((liftExpr k).subst ρ) := by
  norm
private theorem open_output (Γ A B e x y p d : Finite.Expression V) :
    (liftRule Template.openRule).conclusion.subst ![Γ,A,B,e,x,y,p,d] =
      Finite.Fiber.term (Finite.Fiber.extend Γ (source Γ A B e x y p))
        (pathFamily Γ (source Γ A B e x y p) (center Γ A B e x y p d))
        ((liftExpr Template.data.2.2.1).subst ![Γ,A,B,e,x,y,p,d]) := by
  have h := path_lift_subst (.var 0) Template.P Template.data.1 Template.data.2.2.1 ![Γ,A,B,e,x,y,p,d]
  change (liftRule Template.openRule).conclusion.subst ![Γ,A,B,e,x,y,p,d] =
    Finite.Fiber.term (Finite.Fiber.extend Γ ((liftExpr Template.P).subst ![Γ,A,B,e,x,y,p,d]))
      (pathFamily Γ ((liftExpr Template.P).subst ![Γ,A,B,e,x,y,p,d]) (center Γ A B e x y p d))
      ((liftExpr Template.data.2.2.1).subst ![Γ,A,B,e,x,y,p,d]) at h
  rw [source_arity] at h
  exact h

def centerTyped (hA : Finite.Fiber.Ty (Ω := Ω) Γ A) (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A (Finite.Syntax.fiber n) e x y) p)
    (hinj : Finite.Fiber.Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e) (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    Finite.Fiber.Tm (Ω := Ω) Γ (source Γ A (Finite.Syntax.fiber n) e x y p)
      (center Γ A (Finite.Syntax.fiber n) e x y p (fiberWitness Γ A n e y)) := by
  have out := fromSigma (Ω := Ω) Template.centerRule Template.centerProof
    ![Γ,A,Finite.Syntax.fiber n,e,x,y,p,fiberWitness Γ A n e y] (hypotheses hA hn he hx hy hp hinj)
  have h := center_output Γ A (Finite.Syntax.fiber n) e x y p (fiberWitness Γ A n e y)
  rw [h] at out
  exact out

def openContraction (hA : Finite.Fiber.Ty (Ω := Ω) Γ A) (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A (Finite.Syntax.fiber n) e x y) p)
    (hinj : Finite.Fiber.Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e) (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    Σ k, Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ (source Γ A (Finite.Syntax.fiber n) e x y p))
      (pathFamily Γ (source Γ A (Finite.Syntax.fiber n) e x y p)
        (center Γ A (Finite.Syntax.fiber n) e x y p (fiberWitness Γ A n e y))) k := by
  have out := fromSigma (Ω := Ω) Template.openRule Template.openProof
    ![Γ,A,Finite.Syntax.fiber n,e,x,y,p,fiberWitness Γ A n e y] (hypotheses hA hn he hx hy hp hinj)
  refine ⟨(liftExpr Template.data.2.2.1).subst ![Γ,A,Finite.Syntax.fiber n,e,x,y,p,fiberWitness Γ A n e y], ?_⟩
  have h := open_output Γ A (Finite.Syntax.fiber n) e x y p (fiberWitness Γ A n e y)
  rw [h] at out
  exact out

private def rawHypotheses (hB : Finite.Fiber.Ty (Ω := Ω) Γ B)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p)
    (hd : Finite.Fiber.Tm (Ω := Ω) (pairwiseContext Γ (fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y)))
      (pairwiseBody Γ (fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y))) d) :
    ∀ i : Fin 6, Derivation Finite.Fiber.theory Ω
      (((liftRule Template.centerRule).premise i).subst ![Γ,A,B,e,x,y,p,d]) :=
  Fin.cases (by convert hB using 1; norm)
    (Fin.cases (by convert he using 1; norm)
      (Fin.cases (by convert hx using 1; norm)
        (Fin.cases (by convert hy using 1; norm)
          (Fin.cases (by convert hp using 1; norm)
            (Fin.cases ((sixth_eq Γ A B e x y p d).symm ▸ hd) (fun i => nomatch i))))))
def centerTypedRaw (hB : Finite.Fiber.Ty (Ω := Ω) Γ B)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p)
    (hd : Finite.Fiber.Tm (Ω := Ω) (pairwiseContext Γ (fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y)))
      (pairwiseBody Γ (fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y))) d) :
    Finite.Fiber.Tm (Ω := Ω) Γ (source Γ A B e x y p) (center Γ A B e x y p d) := by
  have out := fromSigma (Ω := Ω) Template.centerRule Template.centerProof ![Γ,A,B,e,x,y,p,d]
    (rawHypotheses hB he hx hy hp hd)
  rw [center_output] at out
  exact out

def openContractionRaw (hB : Finite.Fiber.Ty (Ω := Ω) Γ B)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy B (Finite.Fiber.weaken Γ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Γ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Γ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.FiberPathProposition.imagePath Γ A B e x y) p)
    (hd : Finite.Fiber.Tm (Ω := Ω) (pairwiseContext Γ (fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y)))
      (pairwiseBody Γ (fiber Γ A B e (Finite.FiberPathProposition.image Γ A e y))) d) :
    Σ k, Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Γ (source Γ A B e x y p))
      (pathFamily Γ (source Γ A B e x y p) (center Γ A B e x y p d)) k := by
  have out := fromSigma (Ω := Ω) Template.openRule Template.openProof ![Γ,A,B,e,x,y,p,d]
    (rawHypotheses hB he hx hy hp hd)
  rw [open_output] at out
  exact ⟨_,out⟩

variable {Δ σ : Finite.Expression V}
abbrev fiberWitnessUnder (Δ A B e y : Finite.Expression V) :=
  openWitness Δ (fiber Δ A B e (Finite.FiberPathProposition.image Δ A e y))
    (witness (fiber Δ A B e (Finite.FiberPathProposition.image Δ A e y)))
def centerTypedUnder (hA : Finite.Fiber.Ty (Ω := Ω) Δ A)
    (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) (hs : Finite.Fiber.Sub (Ω := Ω) Δ Γ σ)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Δ A)
      (Finite.Fiber.subTy (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) (Finite.Fiber.weaken Δ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Δ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Δ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Δ (Finite.FiberPathProposition.imagePath Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y) p)
    (hinj : Finite.Fiber.Tm (Ω := Ω) (injectivityContext Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e)
      (injectivityBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e) d) :
    Finite.Fiber.Tm (Ω := Ω) Δ (source Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p)
      (center Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p
        (fiberWitnessUnder Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e y)) :=
  centerTypedRaw ((finiteType hn).substitute hs) he hx hy hp
    (propositionOpen (Finite.FiberUnder.proposition hA hn hs he
      (Finite.FiberPathProposition.imageTyped ((finiteType hn).substitute hs) he hy) hinj))
def openContractionUnder (hA : Finite.Fiber.Ty (Ω := Ω) Δ A)
    (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) (hs : Finite.Fiber.Sub (Ω := Ω) Δ Γ σ)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Δ A)
      (Finite.Fiber.subTy (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) (Finite.Fiber.weaken Δ A)) e)
    (hx : Finite.Fiber.Tm (Ω := Ω) Δ A x) (hy : Finite.Fiber.Tm (Ω := Ω) Δ A y)
    (hp : Finite.Fiber.Tm (Ω := Ω) Δ (Finite.FiberPathProposition.imagePath Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y) p)
    (hinj : Finite.Fiber.Tm (Ω := Ω) (injectivityContext Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e)
      (injectivityBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e) d) :
    Σ k, Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Δ (source Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p))
      (pathFamily Δ (source Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p)
        (center Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e x y p
          (fiberWitnessUnder Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e y))) k :=
  openContractionRaw ((finiteType hn).substitute hs) he hx hy hp
    (propositionOpen (Finite.FiberUnder.proposition hA hn hs he
      (Finite.FiberPathProposition.imageTyped ((finiteType hn).substitute hs) he hy) hinj))
end SquareKit.Internal.DependentJudgments.Finite.FiberPathContraction
