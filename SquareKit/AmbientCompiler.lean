import SquareKit.STLCNaturality
import SquareKit.StaticFunctionSpecialization

/-! A restricted fold of the existing compiler syntax. Certificates admit only
products, functions, unit and primitives, including in open contexts. No sum
operations or dependent products are requested by this interface. -/
noncomputable section
namespace SquareKit.AmbientCompiler
open CategoricalCompiler
universe u v

/-- The supported types, indexed by the original source type. -/
def Supported : Ty → Prop
  | .base | .unit => True
  | .prod a b | .arr a b => Supported a ∧ Supported b
  | .sum _ _ => False

namespace Supported
theorem base : Supported .base := True.intro
theorem unit : Supported .unit := True.intro
theorem prod (ha : Supported a) (hb : Supported b) : Supported (.prod a b) := ⟨ha, hb⟩
theorem arr (ha : Supported a) (hb : Supported b) : Supported (.arr a b) := ⟨ha, hb⟩
end Supported

abbrev SupportedCtx (Γ : Ctx) := ∀ a ∈ Γ, Supported a

theorem supported_head (h : SupportedCtx (a :: Γ)) : Supported a := h a (by simp)
theorem supported_tail (h : SupportedCtx (a :: Γ)) : SupportedCtx Γ :=
  fun b hb => h b (by simp [hb])
theorem supported_cons (ha : Supported a) (hΓ : SupportedCtx Γ) : SupportedCtx (a :: Γ) := by
  intro b hb
  rcases List.mem_cons.mp hb with h | h
  · subst b; exact ha
  · exact hΓ b h

theorem supported_context : {Γ : Ctx} → SupportedCtx Γ → Supported (context Γ)
  | [], _ => .unit
  | _ :: _, h => .prod (supported_context (supported_tail h)) (supported_head h)

theorem supported_var (v : Var Γ a) (h : SupportedCtx Γ) : Supported a := by
  induction v with
  | here => exact supported_head h
  | there v ih => exact ih (supported_tail h)

/-- Evidence only; every constructor indexes an existing source term. -/
inductive Admitted {Prim : Ty → Ty → Type} : {Γ : Ctx} → {a : Ty} → Term Prim Γ a → Type
  | var (v : Var Γ a) : Admitted (.var v)
  | unit : Admitted (.unit : Term Prim Γ .unit)
  | pair {t : Term Prim Γ a} {s : Term Prim Γ b} : Admitted t → Admitted s → Admitted (.pair t s)
  | fst {t : Term Prim Γ (.prod a b)} : Supported b → Admitted t → Admitted (.fst t)
  | snd {t : Term Prim Γ (.prod a b)} : Supported a → Admitted t → Admitted (.snd t)
  | lam {t : Term Prim (a :: Γ) b} : Admitted t → Admitted (.lam t)
  | app {t : Term Prim Γ (.arr a b)} {s : Term Prim Γ a} :
      Supported a → Admitted t → Admitted s → Admitted (.app t s)
  | letE {t : Term Prim Γ a} {s : Term Prim (a :: Γ) b} :
      Supported a → Admitted t → Admitted s → Admitted (.letE t s)
  | prim {t : Term Prim Γ a} (p : Prim a b) : Supported a → Admitted t → Admitted (.prim p t)

theorem admitted_unique {Prim : Ty → Ty → Type} {t : Term Prim Γ a}
    (h k : Admitted t) : h = k := by
  induction h <;> cases k <;> congr 1 <;> aesop

instance {Prim : Ty → Ty → Type} {t : Term Prim Γ a} : Subsingleton (Admitted t) :=
  ⟨admitted_unique⟩

variable {O : Type u} (C : CategoryOps.{u,v} O)

/-- Only supported object types are interpreted. The product and exponential
operations are selected at source types; global closure of O is not required. -/
structure Model (Prim : Ty → Ty → Type) where
  obj : (a : Ty) → Supported a → O
  terminal : {a : Ty} → {ha : Supported a} → C.Hom (obj a ha) (obj .unit .unit)
  fst : {a b : Ty} → {ha : Supported a} → {hb : Supported b} →
    C.Hom (obj (.prod a b) (.prod ha hb)) (obj a ha)
  snd : {a b : Ty} → {ha : Supported a} → {hb : Supported b} →
    C.Hom (obj (.prod a b) (.prod ha hb)) (obj b hb)
  pair : {a b c : Ty} → {ha : Supported a} → {hb : Supported b} → {hc : Supported c} →
    C.Hom (obj a ha) (obj b hb) → C.Hom (obj a ha) (obj c hc) →
      C.Hom (obj a ha) (obj (.prod b c) (.prod hb hc))
  curry : {x a b : Ty} → {hx : Supported x} → {ha : Supported a} → {hb : Supported b} →
    C.Hom (obj (.prod x a) (.prod hx ha)) (obj b hb) →
      C.Hom (obj x hx) (obj (.arr a b) (.arr ha hb))
  apply : {a b : Ty} → {ha : Supported a} → {hb : Supported b} →
    C.Hom (obj (.prod (.arr a b) a) (.prod (.arr ha hb) ha)) (obj b hb)
  primitive : {a b : Ty} → {ha : Supported a} → {hb : Supported b} →
    Prim a b → C.Hom (obj a ha) (obj b hb)

variable {C} {Prim : Ty → Ty → Type}

def compileVar (M : Model C Prim) {Γ a} (hΓ : SupportedCtx Γ) (ha : Supported a)
    (v : Var Γ a) : C.Hom (M.obj (context Γ) (supported_context hΓ)) (M.obj a ha) := by
  induction v with
  | here => exact M.snd (ha := supported_context (supported_tail hΓ)) (hb := ha)
  | there v ih =>
    exact C.comp (ih (supported_tail hΓ) ha)
      (M.fst (ha := supported_context (supported_tail hΓ)) (hb := supported_head hΓ))

def compile (M : Model C Prim) {Γ a} (hΓ : SupportedCtx Γ) (ha : Supported a)
    {t : Term Prim Γ a} (h : Admitted t) :
    C.Hom (M.obj (context Γ) (supported_context hΓ)) (M.obj a ha) := by
  induction h with
  | var v => exact compileVar M hΓ ha v
  | unit => exact M.terminal
  | pair ht hs it is => exact M.pair (it hΓ ha.1) (is hΓ ha.2)
  | fst hb ht it => exact C.comp (M.fst (ha := ha) (hb := hb)) (it hΓ (.prod ha hb))
  | snd hb ht it => exact C.comp (M.snd (ha := hb) (hb := ha)) (it hΓ (.prod hb ha))
  | lam ht it => exact M.curry (ha := ha.1) (it (supported_cons ha.1 hΓ) ha.2)
  | app hb ht hs it is =>
    exact C.comp (M.apply (ha := hb) (hb := ha)) (M.pair (it hΓ (.arr hb ha)) (is hΓ hb))
  | letE hb ht hs it is =>
    exact C.comp (is (supported_cons hb hΓ) ha) (M.pair C.ident (it hΓ hb))
  | prim p hb ht it => exact C.comp (M.primitive (ha := hb) (hb := ha) p) (it hΓ hb)

/-- Construct the supported object interpretation from existing dictionaries. -/
def objects (T : TerminalOps C) (P : ProductOps C) (H : ClosedOps C P) (base : O) :
    (a : Ty) → Supported a → O
  | .base, _ => base
  | .unit, _ => T.unit
  | .prod a b, h => P.prod (objects T P H base a h.1) (objects T P H base b h.2)
  | .arr a b, h => H.exp (objects T P H base a h.1) (objects T P H base b h.2)
  | .sum _ _, h => False.elim h

/-- Global cartesian closed dictionaries instantiate the selected interface. -/
def closed (T : TerminalOps C) (P : ProductOps C) (H : ClosedOps C P) (base : O)
    (primitive : {a b : Ty} → {ha : Supported a} → {hb : Supported b} →
      Prim a b → C.Hom (objects T P H base a ha) (objects T P H base b hb)) : Model C Prim where
  obj := objects T P H base
  terminal := T.terminal
  fst := P.fst
  snd := P.snd
  pair := P.pair
  curry := H.curry
  apply := H.evaluation
  primitive := primitive

theorem supported_firstOrder (a : FirstOrderCompiler.Ty) : Supported (StaticFunction.sourceTy a) := by
  induction a with
  | base => exact .base
  | unit => exact .unit
  | prod a b ha hb => exact .prod ha hb

theorem supported_sourceCtx (Γ : FirstOrderCompiler.Ctx) : SupportedCtx (StaticFunction.sourceCtx Γ) := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact supported_firstOrder b

def Admitted.rename {t : Term Prim Γ a} (h : Admitted t) (r : Term.Ren Γ Δ) :
    Admitted (Term.rename r t) := by
  induction h generalizing Δ with
  | var v => exact .var _
  | unit => exact .unit
  | pair ht hs it is => exact .pair (it r) (is r)
  | fst hb ht it => exact .fst hb (it r)
  | snd hb ht it => exact .snd hb (it r)
  | lam ht it => exact .lam (it (Term.liftRen r))
  | app hb ht hs it is => exact .app hb (it r) (is r)
  | letE hb ht hs it is => exact .letE hb (it r) (is (Term.liftRen r))
  | prim p hb ht it => exact .prim p hb (it r)

def Admitted.subst {t : Term Prim Γ a} (h : Admitted t) (s : Term.Sub Prim Γ Δ)
    (hs : ∀ {b} (v : Var Γ b), Admitted (s v)) : Admitted (Term.subst s t) := by
  induction h generalizing Δ with
  | var v => exact hs v
  | unit => exact .unit
  | pair ht hu it iu => exact .pair (it s hs) (iu s hs)
  | fst hb ht it => exact .fst hb (it s hs)
  | snd hb ht it => exact .snd hb (it s hs)
  | lam ht it =>
    apply Admitted.lam
    apply it (Term.liftSub s)
    intro b v
    cases v with
    | here => exact .var .here
    | there v => exact (hs v).rename (fun w => .there w)
  | app hb ht hu it iu => exact .app hb (it s hs) (iu s hs)
  | letE hb ht hu it iu =>
    apply Admitted.letE hb (it s hs)
    apply iu (Term.liftSub s)
    intro b v
    cases v with
    | here => exact .var .here
    | there v => exact (hs v).rename (fun w => .there w)
  | prim p hb ht it => exact .prim p hb (it s hs)

def admitted_embed {P : FirstOrderCompiler.Ty → FirstOrderCompiler.Ty → Type}
    (t : FirstOrderCompiler.Term P Γ a) : Admitted (StaticFunction.embed t) := by
  induction t with
  | var v => exact .var _
  | unit => exact .unit
  | pair t s it is => exact .pair it is
  | fst t it => exact .fst (supported_firstOrder _) it
  | snd t it => exact .snd (supported_firstOrder _) it
  | letE t s it is => exact .letE (supported_firstOrder _) it is
  | prim p t it => exact .prim (.op p) (supported_firstOrder _) it

/-- Includes the arrow-valued bound variable in the existing mapPair source. -/
def admitted_source {P : FirstOrderCompiler.Ty → FirstOrderCompiler.Ty → Type}
    (e : StaticFunction.Expr P Γ a) : Admitted e.source := by
  induction e with
  | value t => exact admitted_embed t
  | apply body arg ih => exact .app (supported_firstOrder _) (.lam (admitted_embed body)) ih
  | pair t s it is => exact .pair it is
  | fst t it => exact .fst (supported_firstOrder _) it
  | snd t it => exact .snd (supported_firstOrder _) it
  | mapPair body arg ih =>
    exact .app (.arr (supported_firstOrder _) (supported_firstOrder _))
      (.lam (.pair
        (.app (supported_firstOrder _) (.var .here) (.fst (supported_firstOrder _) (ih.rename _)))
        (.app (supported_firstOrder _) (.var .here) (.snd (supported_firstOrder _) (ih.rename _)))))
      (.lam (admitted_embed body))

/-- Restriction of a genuine full interpretation, used only for compatibility. -/
def restrict {A : Ty → O} (M : STLCNaturality.Model C Prim A) : Model C Prim where
  obj a _ := A a
  terminal := M.terminal
  fst := M.fst
  snd := M.snd
  pair := M.pair
  curry := M.curry
  apply := M.apply
  primitive := M.primitive

theorem compileVar_restrict {A : Ty → O} (M : STLCNaturality.Model C Prim A)
    (hΓ : SupportedCtx Γ) (ha : Supported a) (v : Var Γ a) :
    compileVar (restrict M) hΓ ha v = STLCNaturality.compileVar M v := by
  induction v with
  | here => rfl
  | there v ih => exact congrArg (fun f => C.comp f M.fst) (ih (supported_tail hΓ) ha)

theorem compile_restrict {A : Ty → O} (M : STLCNaturality.Model C Prim A)
    (hΓ : SupportedCtx Γ) (ha : Supported a) {t : Term Prim Γ a} (h : Admitted t) :
    compile (restrict M) hΓ ha h = STLCNaturality.compile M t := by
  induction h with
  | var v => exact compileVar_restrict M hΓ ha v
  | unit => rfl
  | pair ht hs it is => exact congrArg₂ M.pair (it hΓ ha.1) (is hΓ ha.2)
  | fst hb ht it => exact congrArg (fun f => C.comp M.fst f) (it hΓ (.prod ha hb))
  | snd hb ht it => exact congrArg (fun f => C.comp M.snd f) (it hΓ (.prod hb ha))
  | lam ht it => exact congrArg M.curry (it (supported_cons ha.1 hΓ) ha.2)
  | app hb ht hs it is =>
    exact congrArg (C.comp M.apply)
      (congrArg₂ M.pair (it hΓ (.arr hb ha)) (is hΓ hb))
  | letE hb ht hs it is =>
    exact congrArg₂ C.comp (is (supported_cons hb hΓ) ha)
      (congrArg (M.pair C.ident) (it hΓ hb))
  | prim p hb ht it => exact congrArg (C.comp (M.primitive p)) (it hΓ hb)

/-- The old theorem follows under its original assumptions. -/
theorem compile_sound (K : Target Prim) {B : Type}
    {meaning : {a b : Ty} → Prim a b → Val B a → Val B b}
    (S : Sound B K meaning) (hΓ : SupportedCtx Γ) (ha : Supported a)
    {t : Term Prim Γ a} (h : Admitted t) (ρ : Val B (context Γ)) :
    S.denote (compile (restrict (STLCNaturality.ofTarget K)) hΓ ha h) ρ = eval meaning t ρ := by
  rw [compile_restrict, STLCNaturality.compile_ofTarget]
  exact CategoricalCompiler.compile_sound K S t ρ

end SquareKit.AmbientCompiler
