import SquareKit.Internal.DependentJudgments.Sigma.EmbeddingGraph
import SquareKit.Internal.DependentJudgments.Finite.FiberPathContractibility

/-! Generic path-fiber contractions supplied by finite injectivity. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Embedding.Generic
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace S
open SquareKit.Internal.DependentJudgments.Sigma Sigma.EmbeddingGraph Sigma.EmbeddingGraph.Original Sigma.FiberPathClosure
variable {V : Type} {Ω : List (Sigma.Judgment V)} {Γ A C e : Sigma.Expression V}
private def genericPath (hA : Sigma.Ty (Ω := Ω) Γ A) (hC : Sigma.Ty (Ω := Ω) Γ C)
    (he : Sigma.Tm (Ω := Ω) (Sigma.extend Γ A) (Sigma.subTy C (Sigma.weaken Γ A)) e) :
    Sigma.Tm (Ω := Ω) (H Γ A C e)
      (Sigma.FiberPathEncoding.imagePath (H Γ A C e)
        (Sigma.subTy (X Γ A) (w Γ A C e)) (Sigma.subTy (Y Γ A C) (w Γ A C e))
        (Sigma.subTm (map Γ A e) (Sigma.lift (H Γ A C e) (X Γ A) (w Γ A C e)))
        (Sigma.subTm (firstPoint Γ A) (w Γ A C e)) (Sigma.subTm (secondPoint Γ A) (w Γ A C e)))
      (Sigma.generic (G Γ A) (R Γ A C e)) := by
  have hR := InjectiveFiber.imageRelationType hA hC he
  have hs := InjectiveFiber.genericBaseSub hA
  have hp := hR.generic.convert (Sigma.Equal.subTy (imageEq hA he) (.reflexive _))
  exact hp.convert (imagePathSub hR.weaken (hC.substitute hs)
    (FiberNormalization.pulledMapType hA hC he hs) (InjectiveFiber.genericFirstTerm hA) (InjectiveFiber.genericSecondTerm hA))
end S
namespace F
open Finite.Fiber
variable {V : Type} {Ω : List (Finite.Judgment V)} {Γ A C e : Finite.Expression V}
private abbrev G (Γ A : Finite.Expression V) := pairwiseContext Γ A
private abbrev s (Γ A : Finite.Expression V) := genericBase Γ A
private abbrev X (Γ A : Finite.Expression V) := Finite.Fiber.subTy A (s Γ A)
private abbrev Y (Γ A C : Finite.Expression V) := Finite.Fiber.subTy C (s Γ A)
private abbrev map (Γ A e : Finite.Expression V) := Finite.Fiber.subTm e (Finite.Fiber.lift (G Γ A) A (s Γ A))
private abbrev R (Γ A C e : Finite.Expression V) := imageRelation Γ A C e
abbrev H (Γ A C e : Finite.Expression V) := injectivityContext Γ A C e
private abbrev w (Γ A C e : Finite.Expression V) := Finite.Fiber.weaken (G Γ A) (R Γ A C e)
private abbrev AH (Γ A C e : Finite.Expression V) := Finite.Fiber.subTy (X Γ A) (w Γ A C e)
private abbrev BH (Γ A C e : Finite.Expression V) := Finite.Fiber.subTy (Y Γ A C) (w Γ A C e)
private abbrev eH (Γ A C e : Finite.Expression V) := Finite.Fiber.subTm (map Γ A e) (Finite.Fiber.lift (H Γ A C e) (X Γ A) (w Γ A C e))
private abbrev xH (Γ A C e : Finite.Expression V) := Finite.Fiber.subTm (genericFirst Γ A) (w Γ A C e)
private abbrev yH (Γ A C e : Finite.Expression V) := Finite.Fiber.subTm (genericSecond Γ A) (w Γ A C e)
private abbrev pH (Γ A C e : Finite.Expression V) := Finite.Fiber.generic (G Γ A) (R Γ A C e)
private abbrev liftRule (r : Rule Sigma.signature) : Rule Finite.signature := Finite.FiberPathProposition.liftRule r
private def retain (r : Rule Sigma.signature) (d : Derivation Sigma.theory (List.ofFn r.premise) r.conclusion) :
    Derivation Finite.Fiber.theory (List.ofFn (liftRule r).premise) (liftRule r).conclusion := by
  apply Finite.Reindexing.retain.transport
  simpa only [liftRule, Finite.FiberPathProposition.liftRule, Rule.inl, List.map_ofFn, Function.comp_def] using
    (((((((d.inl Pi.rule).inl Truncation.rule).inl PredicateCode.rule).inl Proposition.rule).inl IndexedBase.rule).inl LocalLogic.rule).inl Finite.rule)
private abbrev prem : Fin 3 → Sigma.Judgment (Fin 4) :=
  ![Sigma.family (.var 0) (.var 1), Sigma.family (.var 0) (.var 2),
    Sigma.term (Sigma.extend (.var 0) (.var 1)) (Sigma.subTy (.var 2) (Sigma.weaken (.var 0) (.var 1))) (.var 3)]
local macro "norm" : tactic =>
  `(tactic| (change Atom.pred _ _ = Atom.pred _ _; congr 1; funext j; fin_cases j <;>
    (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))))
private def hypothesis (i : Fin 3) : Derivation Sigma.theory (List.ofFn prem) (prem i) := .hypothesis (List.mem_ofFn.mpr ⟨i,rfl⟩)
private def rRule : Rule Sigma.signature := {
  parameterCount := 4, hypotheses := 3, premise := prem,
  conclusion := Sigma.family (Sigma.pairwiseContext (.var 0) (.var 1)) (Sigma.InjectiveFiber.imageRelation (.var 0) (.var 1) (.var 2) (.var 3)) }
private def rProof : Derivation Sigma.theory (List.ofFn rRule.premise) rRule.conclusion :=
  Sigma.InjectiveFiber.imageRelationType (hypothesis 0) (hypothesis 1) (hypothesis 2)
private def rType (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy C (Finite.Fiber.weaken Γ A)) e) : Ty (Ω := Ω) (G Γ A) (R Γ A C e) := by
  have out := Derivation.instantiateRule (Ω := Ω) (retain rRule rProof) ![Γ,A,C,e]
    (Fin.cases (by convert hA using 1; norm) (Fin.cases (by convert hC using 1; norm)
      (Fin.cases (by convert he using 1; norm) (fun i => nomatch i))))
  convert out using 1
  norm

private def baseSub (hA : Ty (Ω := Ω) Γ A) : Sub (Ω := Ω) (G Γ A) Γ (s Γ A) :=
  hA.weaken.comp (hA.substitute hA.weaken).weaken
private def firstTyped (hA : Ty (Ω := Ω) Γ A) : Tm (Ω := Ω) (G Γ A) (X Γ A) (genericFirst Γ A) :=
  (hA.generic.substitute (hA.substitute hA.weaken).weaken).convert (hA.subComp hA.weaken (hA.substitute hA.weaken).weaken)
private def secondTyped (hA : Ty (Ω := Ω) Γ A) : Tm (Ω := Ω) (G Γ A) (X Γ A) (genericSecond Γ A) :=
  (hA.substitute hA.weaken).generic.convert (hA.subComp hA.weaken (hA.substitute hA.weaken).weaken)
private def pRule : Rule Sigma.signature := {
  parameterCount := 4, hypotheses := 3, premise := prem,
  conclusion := Sigma.term (Sigma.EmbeddingGraph.Original.H (.var 0) (.var 1) (.var 2) (.var 3)) (Sigma.FiberPathEncoding.imagePath (Sigma.EmbeddingGraph.Original.H (.var 0) (.var 1) (.var 2) (.var 3)) (Sigma.subTy (Sigma.EmbeddingGraph.Original.X (.var 0) (.var 1)) (Sigma.EmbeddingGraph.Original.w (.var 0) (.var 1) (.var 2) (.var 3))) (Sigma.subTy (Sigma.EmbeddingGraph.Original.Y (.var 0) (.var 1) (.var 2)) (Sigma.EmbeddingGraph.Original.w (.var 0) (.var 1) (.var 2) (.var 3))) (Sigma.subTm (Sigma.EmbeddingGraph.Original.map (.var 0) (.var 1) (.var 3)) (Sigma.lift (Sigma.EmbeddingGraph.Original.H (.var 0) (.var 1) (.var 2) (.var 3)) (Sigma.EmbeddingGraph.Original.X (.var 0) (.var 1)) (Sigma.EmbeddingGraph.Original.w (.var 0) (.var 1) (.var 2) (.var 3)))) (Sigma.subTm (Sigma.InjectiveFiber.genericFirst (.var 0) (.var 1)) (Sigma.EmbeddingGraph.Original.w (.var 0) (.var 1) (.var 2) (.var 3))) (Sigma.subTm (Sigma.InjectiveFiber.genericSecond (.var 0) (.var 1)) (Sigma.EmbeddingGraph.Original.w (.var 0) (.var 1) (.var 2) (.var 3)))) (Sigma.generic (Sigma.EmbeddingGraph.Original.G (.var 0) (.var 1)) (Sigma.EmbeddingGraph.Original.R (.var 0) (.var 1) (.var 2) (.var 3))) }
private def pProof : Derivation Sigma.theory (List.ofFn pRule.premise) pRule.conclusion :=
  S.genericPath (hypothesis 0) (hypothesis 1) (hypothesis 2)
private abbrev liftExpr {W : Type} := @Finite.FiberPathProposition.liftExpr W
private abbrev liftAtom {W : Type} (q : Sigma.Judgment W) : Finite.Judgment W :=
  ((((((q.inl Pi.extraSignature).inl Truncation.extraSignature).inl PredicateCode.extraSignature).inl Proposition.extraSignature).inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private theorem typed_image_lift {W : Type} (g a b e x y p : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftAtom (Sigma.term g (Sigma.FiberPathEncoding.imagePath g a b e x y) p)).subst ρ =
      Finite.Fiber.term ((liftExpr g).subst ρ)
        (Finite.FiberPathProposition.imagePath ((liftExpr g).subst ρ) ((liftExpr a).subst ρ) ((liftExpr b).subst ρ)
          ((liftExpr e).subst ρ) ((liftExpr x).subst ρ) ((liftExpr y).subst ρ)) ((liftExpr p).subst ρ) := by
  norm
namespace PTemplate
private abbrev g := Sigma.EmbeddingGraph.Original.H (.var 0 : Sigma.Expression (Fin 4)) (.var 1) (.var 2) (.var 3)
private abbrev w := Sigma.EmbeddingGraph.Original.w (.var 0 : Sigma.Expression (Fin 4)) (.var 1) (.var 2) (.var 3)
private abbrev a := Sigma.subTy (Sigma.EmbeddingGraph.Original.X (.var 0) (.var 1)) w
private abbrev b := Sigma.subTy (Sigma.EmbeddingGraph.Original.Y (.var 0) (.var 1) (.var 2)) w
private abbrev f := Sigma.subTm (Sigma.EmbeddingGraph.Original.map (.var 0) (.var 1) (.var 3))
    (Sigma.lift g (Sigma.EmbeddingGraph.Original.X (.var 0) (.var 1)) w)
private abbrev x := Sigma.subTm (Sigma.InjectiveFiber.genericFirst (.var 0) (.var 1)) w
private abbrev y := Sigma.subTm (Sigma.InjectiveFiber.genericSecond (.var 0) (.var 1)) w
private abbrev p : Sigma.Expression (Fin 4) := Sigma.generic (Sigma.pairwiseContext (.var 0) (.var 1)) (Sigma.InjectiveFiber.imageRelation (.var 0) (.var 1) (.var 2) (.var 3))
end PTemplate
private theorem p_g (Γ A C e : Finite.Expression V) : (liftExpr PTemplate.g).subst ![Γ,A,C,e] = H Γ A C e := by
    repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem p_a (Γ A C e : Finite.Expression V) : (liftExpr PTemplate.a).subst ![Γ,A,C,e] = AH Γ A C e := by
    repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem p_b (Γ A C e : Finite.Expression V) : (liftExpr PTemplate.b).subst ![Γ,A,C,e] = BH Γ A C e := by
    repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem lift_subTm {W : Type} (t σ : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftExpr (Sigma.subTm t σ)).subst ρ = Finite.Fiber.subTm ((liftExpr t).subst ρ) ((liftExpr σ).subst ρ) := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem lift_lift {W : Type} (g a σ : Sigma.Expression W) (ρ : W → Finite.Expression V) :
    (liftExpr (Sigma.lift g a σ)).subst ρ = Finite.Fiber.lift ((liftExpr g).subst ρ) ((liftExpr a).subst ρ) ((liftExpr σ).subst ρ) := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem p_map (Γ A C e : Finite.Expression V) :
    (liftExpr (Sigma.EmbeddingGraph.Original.map (.var 0) (.var 1) (.var 3))).subst ![Γ,A,C,e] = map Γ A e := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem p_X (Γ A C e : Finite.Expression V) :
    (liftExpr (Sigma.EmbeddingGraph.Original.X (.var 0) (.var 1))).subst ![Γ,A,C,e] = X Γ A := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem p_w (Γ A C e : Finite.Expression V) : (liftExpr PTemplate.w).subst ![Γ,A,C,e] = w Γ A C e := by
  repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem p_f (Γ A C e : Finite.Expression V) : (liftExpr PTemplate.f).subst ![Γ,A,C,e] = eH Γ A C e := by
  unfold PTemplate.f
  rw [lift_subTm, lift_lift, p_map, p_g, p_X, p_w]
private theorem p_x (Γ A C e : Finite.Expression V) : (liftExpr PTemplate.x).subst ![Γ,A,C,e] = xH Γ A C e := by
    repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem p_y (Γ A C e : Finite.Expression V) : (liftExpr PTemplate.y).subst ![Γ,A,C,e] = yH Γ A C e := by
    repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem p_p (Γ A C e : Finite.Expression V) : (liftExpr PTemplate.p).subst ![Γ,A,C,e] = pH Γ A C e := by
    repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i)
private theorem path_output (Γ A C e : Finite.Expression V) :
    (liftRule pRule).conclusion.subst ![Γ,A,C,e] =
    Finite.Fiber.term (H Γ A C e)
      (Finite.FiberPathProposition.imagePath (H Γ A C e) (AH Γ A C e) (BH Γ A C e) (eH Γ A C e) (xH Γ A C e) (yH Γ A C e)) (pH Γ A C e) := by
  have out := typed_image_lift PTemplate.g PTemplate.a PTemplate.b PTemplate.f PTemplate.x PTemplate.y PTemplate.p ![Γ,A,C,e]
  rw [p_g, p_a, p_b, p_f, p_x, p_y, p_p] at out
  exact out
private def pTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy C (Finite.Fiber.weaken Γ A)) e) :
    Tm (Ω := Ω) (H Γ A C e)
      (Finite.FiberPathProposition.imagePath (H Γ A C e) (AH Γ A C e) (BH Γ A C e) (eH Γ A C e) (xH Γ A C e) (yH Γ A C e)) (pH Γ A C e) := by
  have out := Derivation.instantiateRule (Ω := Ω) (retain pRule pProof) ![Γ,A,C,e]
    (Fin.cases (by convert hA using 1; norm) (Fin.cases (by convert hC using 1; norm)
      (Fin.cases (by convert he using 1; norm) (fun i => nomatch i))))
  rw [path_output] at out
  exact out

private def aTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy C (Finite.Fiber.weaken Γ A)) e) : Ty (Ω := Ω) (H Γ A C e) (AH Γ A C e) :=
  (hA.substitute (baseSub hA)).substitute (rType hA hC he).weaken

private def eTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy C (Finite.Fiber.weaken Γ A)) e) : Tm (Ω := Ω) (Finite.Fiber.extend (H Γ A C e) (AH Γ A C e)) (Finite.Fiber.subTy (BH Γ A C e) (Finite.Fiber.weaken (H Γ A C e) (AH Γ A C e))) (eH Γ A C e) :=
  pulledMapType (hA.substitute (baseSub hA)) (hC.substitute (baseSub hA)) (pulledMapType hA hC he (baseSub hA)) (rType hA hC he).weaken

private def xTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy C (Finite.Fiber.weaken Γ A)) e) : Tm (Ω := Ω) (H Γ A C e) (AH Γ A C e) (xH Γ A C e) :=
  (firstTyped hA).substitute (rType hA hC he).weaken

private def yTyped (hA : Ty (Ω := Ω) Γ A) (hC : Ty (Ω := Ω) Γ C)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy C (Finite.Fiber.weaken Γ A)) e) : Tm (Ω := Ω) (H Γ A C e) (AH Γ A C e) (yH Γ A C e) :=
  (secondTyped hA).substitute (rType hA hC he).weaken
end F
end SquareKit.Internal.DependentJudgments.Finite.Embedding.Generic
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Embedding.Generic.F
open SquareKit SquareKit.Internal.DependentJudgments GuardedTheory Finite.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Finite.Judgment V)}
variable {Γ A B C e x y p n d : Finite.Expression V}
private abbrev liftS := @Finite.FiberPathProposition.liftExpr
private abbrev liftP {W : Type} (q : Proposition.Expression W) : Finite.Expression W :=
  ((q.inl IndexedBase.extraSignature).inl LocalLogic.extraSignature).inl Finite.extraSignature
private abbrev KTemplate : Sigma.Expression (Fin 7) :=
  Sigma.FiberPathEncoding.target (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
private def recipe {W : Type} (q : Finite.Expression W) (a b : W → Finite.Expression V)
    (h : ∀ w, Equal (Ω := Ω) (a w) (b w)) : Equal (Ω := Ω) (q.subst a) (q.subst b) := by
  induction q with
  | leaf w => exact h w
  | node op args ih => exact Derivation.congruence op ih
private def injContextCongr (h : Equal (Ω := Ω) B C) :
    Equal (Ω := Ω) (injectivityContext Γ A B e) (injectivityContext Γ A C e) := by
  have out := recipe (injectivityContext (.var 0) (.var 1) (.var 2) (.var 3) : Finite.Expression (Fin 4))
    ![Γ,A,B,e] ![Γ,A,C,e] (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases h (Fin.cases (.reflexive _) (fun i => nomatch i)))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
private def injBodyCongr (h : Equal (Ω := Ω) B C) :
    Equal (Ω := Ω) (injectivityBody Γ A B e) (injectivityBody Γ A C e) := by
  have out := recipe (injectivityBody (.var 0) (.var 1) (.var 2) (.var 3) : Finite.Expression (Fin 4))
    ![Γ,A,B,e] ![Γ,A,C,e] (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases h (Fin.cases (.reflexive _) (fun i => nomatch i)))))
  convert out using 1 <;> (repeat' first | rfl | (change FinitaryTerm.node _ _ = FinitaryTerm.node _ _; congr 1) | (funext i; fin_cases i))
private def convertTerm {g g' a a' t : Finite.Expression V}
    (hg : Equal (Ω := Ω) g g') (ha : Equal (Ω := Ω) a a') (ht : Tm (Ω := Ω) g a t) : Tm (Ω := Ω) g' a' t :=
  Derivation.conversion _ (Fin.cases hg (Fin.cases ha (Fin.cases (.reflexive _) (fun i => nomatch i)))) ht
private def injConvert (h : Equal (Ω := Ω) B C)
    (hd : Tm (Ω := Ω) (injectivityContext Γ A B e) (injectivityBody Γ A B e) d) :
    Tm (Ω := Ω) (injectivityContext Γ A C e) (injectivityBody Γ A C e) d :=
  convertTerm (injContextCongr h) (injBodyCongr h) hd

private def targetCongr (h : Equal (Ω := Ω) B C) :
    Equal (Ω := Ω) (Finite.FiberPathContractibility.target Γ A B e x y p) (Finite.FiberPathContractibility.target Γ A C e x y p) :=
  recipe (liftS KTemplate) ![Γ,A,B,e,x,y,p] ![Γ,A,C,e,x,y,p]
    (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases h
      (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (Fin.cases (.reflexive _) (fun i => nomatch i))))))))
private def contrCongr (h : Equal (Ω := Ω) B C) :
    Equal (Ω := Ω) (Finite.FiberPathContractibility.isContr Γ B) (Finite.FiberPathContractibility.isContr Γ C) :=
  recipe (liftP (Proposition.Contractibility.isContr (.var 0) (.var 1)))
    ![Γ,B] ![Γ,C] (Fin.cases (.reflexive _) (Fin.cases h (fun i => nomatch i)))

private abbrev nG (Γ A n : Finite.Expression V) := Finite.Fiber.subTm n (s Γ A)
private abbrev nH (Γ A C e n : Finite.Expression V) := Finite.Fiber.subTm (nG Γ A n) (w Γ A C e)
private def nGTyped (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) :
    Tm (Ω := Ω) (G Γ A) (Finite.Syntax.base (G Γ A)) (nG Γ A n) :=
  (hn.substitute (baseSub hA)).convert (Finite.Fiber.baseSub (baseSub hA))
private def nHTyped (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e) :
    Tm (Ω := Ω) (H Γ A (Finite.Syntax.fiber n) e) (Finite.Syntax.base (H Γ A (Finite.Syntax.fiber n) e))
      (nH Γ A (Finite.Syntax.fiber n) e n) :=
  ((nGTyped hA hn).substitute (rType hA (finiteType hn) he).weaken).convert (Finite.Fiber.baseSub (rType hA (finiteType hn) he).weaken)
private def finiteCodomain (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e) :
    Equal (Ω := Ω) (BH Γ A (Finite.Syntax.fiber n) e) (Finite.Syntax.fiber (nH Γ A (Finite.Syntax.fiber n) e n)) :=
  (Equal.subTy (finiteSub hn (baseSub hA)) (.reflexive _)).transitive
    (finiteSub (nGTyped hA hn) (rType hA (finiteType hn) he).weaken)

def genericContractibility (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (Finite.Fiber.extend Γ A) (Finite.Fiber.subTy (Finite.Syntax.fiber n) (Finite.Fiber.weaken Γ A)) e)
    (hinj : Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e) (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    Σ t, Tm (Ω := Ω) (H Γ A (Finite.Syntax.fiber n) e)
      (Finite.FiberPathContractibility.isContr (H Γ A (Finite.Syntax.fiber n) e)
        (Finite.FiberPathContractibility.target (H Γ A (Finite.Syntax.fiber n) e) (AH Γ A (Finite.Syntax.fiber n) e)
          (BH Γ A (Finite.Syntax.fiber n) e) (eH Γ A (Finite.Syntax.fiber n) e)
          (xH Γ A (Finite.Syntax.fiber n) e) (yH Γ A (Finite.Syntax.fiber n) e) (pH Γ A (Finite.Syntax.fiber n) e))) t := by
  have hC := finiteType hn
  have hs := baseSub hA
  have hw := (rType hA hC he).weaken
  obtain ⟨dG,hdG⟩ := pulledInjectivity hA hC he hinj hs
  obtain ⟨dH,hdH⟩ := pulledInjectivity (hA.substitute hs) (hC.substitute hs) (pulledMapType hA hC he hs) hdG hw
  have eqB := finiteCodomain hA hn he
  have heH := (eTyped hA hC he).convert (Equal.subTy eqB (.reflexive _))
  have hp := (pTyped hA hC he).convert (Equal.identity eqB (.reflexive _) (.reflexive _))
  have ht := Finite.FiberPathContractibility.contractibleTyped (aTyped hA hC he) (nHTyped hA hn he) heH
    (xTyped hA hC he) (yTyped hA hC he) hp (injConvert eqB hdH)
  exact ⟨_, ht.convert (contrCongr (targetCongr eqB.symmetric))⟩
abbrev originalTarget (Γ A C e : Finite.Expression V) :=
  (liftS (Sigma.EmbeddingGraph.Original.target (.var 0) (.var 1) (.var 2) (.var 3))).subst ![Γ,A,C,e]
private theorem liftS_subst {U W : Type} (q : Sigma.Expression U) (ρ : U → Sigma.Expression W) :
    liftS (q.subst ρ) = (liftS q).subst (fun i => liftS (ρ i)) := by
  simp only [liftS, Finite.FiberPathProposition.liftExpr, Term.inl_subst]
theorem target_eq (Γ A C e : Finite.Expression V) : originalTarget Γ A C e =
    Finite.FiberPathContractibility.target (H Γ A C e) (AH Γ A C e) (BH Γ A C e)
      (eH Γ A C e) (xH Γ A C e) (yH Γ A C e) (pH Γ A C e) := by
  let θ : Fin 7 → Sigma.Expression (Fin 4) := ![PTemplate.g,PTemplate.a,PTemplate.b,PTemplate.f,PTemplate.x,PTemplate.y,PTemplate.p]
  have h := Finite.FiberPathContractibility.Syntax.target_subst (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) θ
  change KTemplate.subst θ = Sigma.EmbeddingGraph.Original.target (.var 0) (.var 1) (.var 2) (.var 3) at h
  unfold originalTarget
  rw [← h, liftS_subst, Term.subst_comp]
  change (liftS KTemplate).subst _ = (liftS KTemplate).subst _
  congr 1
  funext i
  fin_cases i
  · exact p_g Γ A C e
  · exact p_a Γ A C e
  · exact p_b Γ A C e
  · exact p_f Γ A C e
  · exact p_x Γ A C e
  · exact p_y Γ A C e
  · exact p_p Γ A C e
end SquareKit.Internal.DependentJudgments.Finite.Embedding.Generic.F
