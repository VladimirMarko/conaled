import SquareKit.DependentContextualSemantics
import SquareKit.DependentTemplateExtension

/-! Interpret templates by assigning functions to the argument metavariables.
The original signatures may bind. Checking each primitive body suffices
when adding finitely many shared nonbinding operations of finite arity
with arbitrary interpretations. -/
namespace SquareKit.DependentPairJudgments.Contextual.Algebra
open DependentTheoryMaps
variable {S T : Signature} {D V X : Type} {M N : Metavariables}

abbrev Actions (M : Metavariables) (D : Type) :=
  (i : Fin M.count) → (Fin (M.arguments i) → D) → D

def augment (A : Algebra S D) (f : Actions M D) : Algebra (DependentTheoryMaps.extend S M) D where
  op
    | .inl s, a => A.op s a
    | .inr i, a => f i fun j => a j Fin.elim0
  IsType := A.IsType
  Has := A.Has

variable (A : Algebra S D)

def interpretArgs (ρ : V → D) (a : Assignment S M V) : Actions M D :=
  fun i xs => A.eval (Sum.elim xs ρ) (a i)

theorem eval_instantiate (ρ : V → D) (σ : X → Expr S V) (a : Assignment S M V)
    (t : Expr (DependentTheoryMaps.extend S M) X) :
    A.eval ρ (instantiate σ a t) =
      (A.augment (A.interpretArgs ρ a)).eval (fun x => A.eval ρ (σ x)) t := by
  induction t generalizing V with
  | var => rfl
  | @app X s ts ih =>
    cases s with
    | inl s =>
      change A.op s (fun i xs => A.eval (Sum.elim xs ρ)
        (instantiate (Expr.lift σ) (a.weaken _) (ts i))) = A.op s _
      congr 1
      funext i xs
      rw [ih i]
      have wa : A.interpretArgs (Sum.elim xs ρ) (a.weaken _) = A.interpretArgs ρ a := by
        funext j ys
        unfold interpretArgs Assignment.weaken
        rw [A.rename]
        congr 1
        funext v
        cases v <;> rfl
      rw [wa]
      congr 1
      funext v
      cases v with
      | inl => rfl
      | inr x => exact A.rename _ _ (σ x)
    | inr m =>
      rw [instantiate]
      erw [A.subst]
      change A.eval _ (a m) = A.eval (Sum.elim (fun i => (A.augment (A.interpretArgs ρ a)).eval
        (Sum.elim Fin.elim0 (fun x => A.eval ρ (σ x))) (ts i)) ρ) (a m)
      congr 1
      funext v
      cases v with
      | inl i =>
        simp only [Function.comp_apply, Sum.elim_inl]
        erw [ih i]
        congr 1
        funext x
        cases x with
        | inl i => exact i.elim0
        | inr => rfl
      | inr => rfl

theorem eval_includeBody (f : Actions M D) (a : Actions N D) (ρ : X → D)
    (t : Expr (DependentTheoryMaps.extend S N) X) :
    ((A.augment f).augment a).eval ρ (TemplateMap.includeBody M t) =
      (A.augment a).eval ρ t := by
  induction t with
  | var => rfl
  | app s ts ih =>
    cases s with
    | inl s =>
      change A.op s (fun i xs => ((A.augment f).augment a).eval (Sum.elim xs ρ)
        (TemplateMap.includeBody M (ts i))) = A.op s _
      congr 1
      funext i xs
      exact ih i _
    | inr m =>
      change a m (fun i => ((A.augment f).augment a).eval (Sum.elim Fin.elim0 ρ)
        (TemplateMap.includeBody M (ts i))) = a m _
      congr 1
      funext i
      exact ih i _

def Implements (B : Algebra T D) (G : TemplateMap S T) : Prop :=
  ∀ s (a : Actions (symbolMetavariables S s) D),
    (B.augment a).eval Empty.elim (G s) = A.op s a

theorem lifted {B : Algebra T D} {G : TemplateMap S T} (h : A.Implements B G)
    (f : Actions M D) (ρ : V → D) (e : Expr (DependentTheoryMaps.extend S M) V) :
    (B.augment f).eval ρ ((TemplateMap.liftedSyntax G M).act e) = (A.augment f).eval ρ e := by
  induction e with
  | var => rfl
  | @app V s es ih =>
    let next := fun i => (TemplateMap.liftedSyntax G M).act (es i)
    cases s with
    | inl s =>
      change (B.augment f).eval ρ (instantiate Empty.elim next
        (TemplateMap.includeBody M (G s))) = A.op s _
      erw [eval_instantiate, eval_includeBody]
      have empty : (fun x : Empty => (B.augment f).eval ρ (Empty.elim x)) = Empty.elim := by
        funext x
        exact x.elim
      rw [empty, h s]
      congr 1
      funext i xs
      exact ih i _
    | inr m =>
      change f m (fun i => (B.augment f).eval (Sum.elim Fin.elim0 ρ) (next i)) = f m _
      congr 1
      funext i
      exact ih i _

theorem eval_addSymbols (f : Actions M D) (ρ : V → D) (e : Expr S V) :
    (A.augment f).eval ρ ((TemplateMap.addSymbols S M).act e) = A.eval ρ e := by
  induction e with
  | var => rfl
  | app s es ih =>
    change A.op s (fun i xs => (A.augment f).eval (Sum.elim xs ρ)
      ((TemplateMap.addSymbols S M).act (es i))) = A.op s _
    congr 1
    funext i xs
    exact ih i _

/-- The two algebras agree on visible operations and on the interpretation
of judgments. No surjectivity on raw syntax or derivations is required. -/
structure Agreement (B : Algebra T D) (G : SyntaxMap S T) : Prop where
  terms : ∀ {V : Type} (ρ : V → D) (e : Expr S V), B.eval ρ (G.act e) = A.eval ρ e
  types : B.IsType = A.IsType
  membership : B.Has = A.Has

namespace Agreement
variable {A : Algebra S D} {B : Algebra T D} {G : SyntaxMap S T} (h : A.Agreement B G)
include h

theorem fits (Γ : Context S V) (ρ : V → D) : B.Fits (Γ.map G) ρ ↔ A.Fits Γ ρ := by
  simp only [Fits, Context.map_lookup, h.terms, h.membership]

theorem holds (φ : Form S V) (ρ : V → D) :
    B.Holds ρ (Judgment.mapForm G φ) ↔ A.Holds ρ φ := by
  cases φ <;> simp only [Holds, Judgment.mapForm, h.terms, h.types, h.membership]

theorem valid (j : Judgment S) : B.Valid (j.map G) ↔ A.Valid j := by
  simp only [Valid, Judgment.map, h.fits, h.holds]

end Agreement
theorem implements_identity : A.Implements A (TemplateMap.identity S) :=
  fun _ _ => rfl

theorem Implements.comp {U : Signature} {A : Algebra S D} {B : Algebra T D} {C : Algebra U D}
    {G : TemplateMap S T} {H : TemplateMap T U} (g : A.Implements B G) (h : B.Implements C H) :
    A.Implements C (TemplateMap.comp G H) :=
  fun s a => (B.lifted h a Empty.elim (G s)).trans (g s a)

/-- One extra operation per argument of the chosen primitive lets a closed
term supply any requested function of that argument's bound variables. -/
theorem probe (B : Algebra T D) (G : TemplateMap S T) (s : S.Symbol)
    (a : Actions (symbolMetavariables S s) D) :
    (B.augment a).eval Empty.elim
      ((TemplateMap.liftedSyntax G _).act (TemplateMap.identity S s)) =
      (B.augment a).eval Empty.elim (G s) := by
  let actual := fun i => (TemplateMap.liftedSyntax G (symbolMetavariables S s)).act
    (metaApplication (M := symbolMetavariables S s) i)
  change (B.augment a).eval Empty.elim (instantiate Empty.elim actual
    (TemplateMap.includeBody _ (G s))) = _
  erw [eval_instantiate, eval_includeBody]
  have arg : (B.augment a).interpretArgs Empty.elim actual = a := by
    funext i xs
    rfl
  rw [arg]
  congr 1
  funext x
  exact x.elim

theorem implements_iff (B : Algebra T D) (G : TemplateMap S T) :
    A.Implements B G ↔ ∀ (M : Metavariables) (f : Actions M D) (e : Expr
      (DependentTheoryMaps.extend S M) Empty),
      (B.augment f).eval Empty.elim ((TemplateMap.liftedSyntax G M).act e) =
        (A.augment f).eval Empty.elim e := by
  constructor
  · exact fun h _ f e => A.lifted h f Empty.elim e
  · intro h s a
    exact (probe B G s a).symm.trans
      ((h _ a (TemplateMap.identity S s)).trans (A.implements_identity s a))

end SquareKit.DependentPairJudgments.Contextual.Algebra
