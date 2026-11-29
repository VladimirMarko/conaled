import SquareKit.AmbientSubstitution

/-! Exact comparison of ambient higher-order interpretation with the existing
static-function residualizer. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace StaticFunction
open FirstOrderCompiler

@[simp] theorem source_context (Γ : Ctx) :
    CategoricalCompiler.context (sourceCtx Γ) = sourceTy (context Γ) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih => exact congrArg (fun x => CategoricalCompiler.Ty.prod x (sourceTy a)) ih

theorem embed_rename {P : Ty → Ty → Type} (t : Term P Γ a)
    (r : Term.Ren Γ Δ) (q : CategoricalCompiler.Term.Ren (sourceCtx Γ) (sourceCtx Δ))
    (h : ∀ {b} (v : Var Γ b), q (sourceVar v) = sourceVar (r v)) :
    embed (Term.rename r t) = CategoricalCompiler.Term.rename q (embed t) := by
  induction t generalizing Δ with
  | var v => exact congrArg CategoricalCompiler.Term.var (h v).symm
  | unit => rfl
  | pair t u it iu => exact congrArg₂ CategoricalCompiler.Term.pair (it r q h) (iu r q h)
  | fst t it => exact congrArg CategoricalCompiler.Term.fst (it r q h)
  | snd t it => exact congrArg CategoricalCompiler.Term.snd (it r q h)
  | letE t u it iu =>
    apply congrArg₂ CategoricalCompiler.Term.letE (it r q h)
    apply iu (Term.liftRen r) (CategoricalCompiler.Term.liftRen q)
    intro b v
    cases v with
    | here => rfl
    | there v => exact congrArg CategoricalCompiler.Var.there (h v)
  | prim p t it => exact congrArg (CategoricalCompiler.Term.prim (.op p)) (it r q h)

theorem embed_subst {P : Ty → Ty → Type} (t : Term P Γ a)
    (s : Term.Sub P Γ Δ) (q : CategoricalCompiler.Term.Sub (SourcePrim P) (sourceCtx Γ) (sourceCtx Δ))
    (h : ∀ {b} (v : Var Γ b), q (sourceVar v) = embed (s v)) :
    embed (Term.subst s t) = CategoricalCompiler.Term.subst q (embed t) := by
  induction t generalizing Δ with
  | var v => exact (h v).symm
  | unit => rfl
  | pair t u it iu => exact congrArg₂ CategoricalCompiler.Term.pair (it s q h) (iu s q h)
  | fst t it => exact congrArg CategoricalCompiler.Term.fst (it s q h)
  | snd t it => exact congrArg CategoricalCompiler.Term.snd (it s q h)
  | letE t u it iu =>
    apply congrArg₂ CategoricalCompiler.Term.letE (it s q h)
    apply iu (Term.liftSub s) (CategoricalCompiler.Term.liftSub q)
    intro b v
    cases v with
    | here => rfl
    | there v =>
      change CategoricalCompiler.Term.rename (fun w => .there w) (q (sourceVar v)) =
        embed (Term.rename (fun w => .there w) (s v))
      rw [h v]
      exact (embed_rename (s v) (fun w => .there w) (fun w => .there w) (fun _ => rfl)).symm
  | prim p t it => exact congrArg (CategoricalCompiler.Term.prim (.op p)) (it s q h)

theorem embed_single {P : Ty → Ty → Type} (t : Term P (a :: Γ) b) (u : Term P Γ a) :
    embed (Term.subst (Term.single u) t) =
      CategoricalCompiler.Term.subst (CategoricalCompiler.Term.single (embed u)) (embed t) :=
  embed_subst t (Term.single u) (CategoricalCompiler.Term.single (embed u))
    (fun v => by cases v <;> rfl)

end StaticFunction

namespace SquareKit.AmbientCompiler
open CategoryTheory CategoricalCompiler
universe u v
variable {O : Type u} [Category.{v} O]
variable {T : TerminalOps (ofCategory O)} {P : ProductOps (ofCategory O)}
  {H : ClosedOps (ofCategory O) P} {B : O}
variable {Prim : FirstOrderCompiler.Ty → FirstOrderCompiler.Ty → Type}
variable (meaning : {a b : Ty} → {ha : Supported a} → {hb : Supported b} →
  StaticFunction.SourcePrim Prim a b → (Object T P H B a ha ⟶ Object T P H B b hb))
variable (TL : TerminalLaws (equality (ofCategory O)) T)
  (PL : ProductLaws (equality (ofCategory O)) P)
  (HL : ClosedLaws (equality (ofCategory O)) P H)

include TL PL HL in
theorem interpret_embed_single (t : FirstOrderCompiler.Term Prim (a :: Γ) b)
    (u : FirstOrderCompiler.Term Prim Γ a) {X : O}
    (ρ : Environment T P H B (supported_sourceCtx Γ) X) :
    interpret meaning (supported_sourceCtx Γ) (supported_firstOrder b)
      (admitted_embed (FirstOrderCompiler.Term.subst (FirstOrderCompiler.Term.single u) t)) ρ =
    interpret meaning (supported_sourceCtx (a :: Γ)) (supported_firstOrder b) (admitted_embed t)
      (extendEnvironment (hΓ := supported_sourceCtx Γ) ρ
        (interpret meaning (supported_sourceCtx Γ) (supported_firstOrder a) (admitted_embed u) ρ)) := by
  let s : Term.Sub (StaticFunction.SourcePrim Prim) (StaticFunction.sourceCtx (a :: Γ)) (StaticFunction.sourceCtx Γ) := Term.single (StaticFunction.embed u)
  let hs : ∀ {c} (v : Var (StaticFunction.sourceCtx (a :: Γ)) c), Admitted (s v) := by
    intro c v
    cases v with
    | here => exact admitted_embed u
    | there v => exact .var v
  refine (interpret_congr meaning _ _ (StaticFunction.embed_single t u) _
    ((admitted_embed t).subst s hs) ρ).trans ?_
  apply interpret_subst meaning TL PL HL (supported_sourceCtx (a :: Γ)) (supported_firstOrder b)
    (admitted_embed t) (supported_sourceCtx Γ) s hs _ ρ
  intro c v
  cases v <;> rfl

include TL PL HL in
theorem interpret_source_residual (e : StaticFunction.Expr Prim Γ a) {X : O}
    (ρ : Environment T P H B (supported_sourceCtx Γ) X) :
    interpret meaning (supported_sourceCtx Γ) (supported_firstOrder a) (admitted_source e) ρ =
    interpret meaning (supported_sourceCtx Γ) (supported_firstOrder a) (admitted_embed e.residual) ρ := by
  induction e with
  | value t => rfl
  | apply body arg ih =>
    change P.pair (H.curry (interpret meaning _ _ (admitted_embed body) (liftEnvironment (hΓ := supported_sourceCtx _) _ ρ)))
      (interpret meaning _ _ (admitted_source arg) ρ) ≫ H.evaluation = _
    rw [interpret_beta meaning TL PL HL, ih]
    exact (interpret_embed_single meaning TL PL HL body arg.residual ρ).symm
  | pair t u it iu => exact congrArg₂ P.pair (it ρ) (iu ρ)
  | fst t it => exact congrArg (fun k => k ≫ P.fst) (it ρ)
  | snd t it => exact congrArg (fun k => k ≫ P.snd) (it ρ)
  | @mapPair a Γ b body arg ih =>
    let f := H.curry (interpret meaning (supported_sourceCtx (_ :: Γ)) (supported_firstOrder _)
      (admitted_embed body) (liftEnvironment (hΓ := supported_sourceCtx Γ) (supported_firstOrder _) ρ))
    let τ : Environment T P H B (supported_cons (.arr (supported_firstOrder a) (supported_firstOrder b)) (supported_sourceCtx Γ)) X :=
      extendEnvironment (hΓ := supported_sourceCtx Γ) (ha := .arr (supported_firstOrder a) (supported_firstOrder b)) ρ f
    have weaken : interpret meaning (supported_cons (.arr (supported_firstOrder _) (supported_firstOrder _)) (supported_sourceCtx Γ))
        (supported_firstOrder _) ((admitted_source arg).rename (fun v => .there v)) τ =
        interpret meaning (supported_sourceCtx Γ) (supported_firstOrder _) (admitted_source arg) ρ :=
      interpret_rename meaning (supported_sourceCtx Γ) _ (admitted_source arg) _ (fun v => .there v) ρ τ (fun _ => rfl)
    let ho := Admitted.pair
      (.app (supported_firstOrder a) (.var (Var.here (Γ := StaticFunction.sourceCtx Γ) (a := .arr (StaticFunction.sourceTy a) (StaticFunction.sourceTy b))))
        (.fst (supported_firstOrder a) ((admitted_source arg).rename (fun v => .there v))))
      (.app (supported_firstOrder a) (.var (Var.here (Γ := StaticFunction.sourceCtx Γ) (a := .arr (StaticFunction.sourceTy a) (StaticFunction.sourceTy b))))
        (.snd (supported_firstOrder a) ((admitted_source arg).rename (fun v => .there v))))
    change P.pair (H.curry (interpret meaning
      (supported_cons (.arr (supported_firstOrder a) (supported_firstOrder b)) (supported_sourceCtx Γ))
      (.prod (supported_firstOrder b) (supported_firstOrder b)) ho
      (liftEnvironment (hΓ := supported_sourceCtx Γ) (.arr (supported_firstOrder a) (supported_firstOrder b)) ρ))) f ≫ H.evaluation = _
    rw [interpret_beta meaning TL PL HL (supported_sourceCtx Γ)
      (.arr (supported_firstOrder a) (supported_firstOrder b))
      (.prod (supported_firstOrder b) (supported_firstOrder b)) ho ρ f]
    change P.pair
      (P.pair f (interpret meaning _ _ ((admitted_source arg).rename (fun v => .there v)) τ ≫ P.fst) ≫ H.evaluation)
      (P.pair f (interpret meaning _ _ ((admitted_source arg).rename (fun v => .there v)) τ ≫ P.snd) ≫ H.evaluation) = _
    rw [weaken, ih]
    apply congrArg₂ P.pair
    · exact (interpret_beta meaning TL PL HL _ _ _ (admitted_embed body) ρ _).trans
        (interpret_embed_single meaning TL PL HL body (.fst arg.residual) ρ).symm
    · exact (interpret_beta meaning TL PL HL _ _ _ (admitted_embed body) ρ _).trans
        (interpret_embed_single meaning TL PL HL body (.snd arg.residual) ρ).symm

end SquareKit.AmbientCompiler
