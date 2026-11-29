import SquareKit.AmbientCompiler
import SquareKit.ClosedMap

/-! Categorical environments for the admitted source fragment. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace SquareKit.AmbientCompiler
open CategoricalCompiler CategoryTheory
universe u v
variable {O : Type u} [Category.{v} O]
variable (T : TerminalOps (ofCategory O)) (P : ProductOps (ofCategory O))
  (H : ClosedOps (ofCategory O) P) (B : O)

abbrev Object (a : Ty) (ha : Supported a) := objects T P H B a ha
abbrev Environment {Γ : Ctx} (hΓ : SupportedCtx Γ) (X : O) :=
  {a : Ty} → (v : Var Γ a) → (X ⟶ Object T P H B a (supported_var v hΓ))

variable {T P H B}

def extendEnvironment {Γ : Ctx} {hΓ : SupportedCtx Γ} {X : O} {a : Ty} {ha : Supported a}
    (ρ : Environment T P H B hΓ X) (x : X ⟶ Object T P H B a ha) :
    Environment T P H B (supported_cons ha hΓ) X := by
  intro b v
  cases v with
  | here => exact x
  | there v => exact ρ v

def liftEnvironment {Γ : Ctx} {hΓ : SupportedCtx Γ} {X : O} {a : Ty} (ha : Supported a)
    (ρ : Environment T P H B hΓ X) :
    Environment T P H B (supported_cons ha hΓ) (P.prod X (Object T P H B a ha)) :=
  extendEnvironment (hΓ := hΓ) (fun v => P.fst ≫ ρ v) P.snd

variable {Prim : Ty → Ty → Type}
variable (meaning : {a b : Ty} → {ha : Supported a} → {hb : Supported b} →
  Prim a b → (Object T P H B a ha ⟶ Object T P H B b hb))

def interpret {Γ a} (hΓ : SupportedCtx Γ) (ha : Supported a) {t : Term Prim Γ a}
    (h : Admitted t) {X : O} (ρ : Environment T P H B hΓ X) : X ⟶ Object T P H B a ha := by
  induction h generalizing X with
  | var v => exact ρ v
  | unit => exact T.terminal
  | pair ht hs it is => exact P.pair (it hΓ ha.1 ρ) (is hΓ ha.2 ρ)
  | fst hb ht it => exact it hΓ (.prod ha hb) ρ ≫ P.fst
  | snd hb ht it => exact it hΓ (.prod hb ha) ρ ≫ P.snd
  | lam ht it => exact H.curry (it (supported_cons ha.1 hΓ) ha.2 (liftEnvironment (hΓ := hΓ) ha.1 ρ))
  | app hb ht hs it is => exact P.pair (it hΓ (.arr hb ha) ρ) (is hΓ hb ρ) ≫ H.evaluation
  | letE hb ht hs it is => exact is (supported_cons hb hΓ) ha (extendEnvironment (hΓ := hΓ) ρ (it hΓ hb ρ))
  | prim p hb ht it => exact it hΓ hb ρ ≫ meaning p

theorem interpret_congr {Γ a} (hΓ : SupportedCtx Γ) (ha : Supported a)
    {t u : Term Prim Γ a} (e : t = u) (ht : Admitted t) (hu : Admitted u)
    {X : O} (ρ : Environment T P H B hΓ X) :
    interpret meaning hΓ ha ht ρ = interpret meaning hΓ ha hu ρ := by
  subst u
  rw [Subsingleton.elim ht hu]


variable (TL : TerminalLaws (equality (ofCategory O)) T)
  (PL : ProductLaws (equality (ofCategory O)) P)
  (HL : ClosedLaws (equality (ofCategory O)) P H)

include PL in
theorem pair_comp {X Y A D : O} (f : Y ⟶ A) (g : Y ⟶ D) (k : X ⟶ Y) :
    k ≫ P.pair f g = P.pair (k ≫ f) (k ≫ g) :=
  PL.pair_comp (equality_congr _) (ofCategory_laws _) ⟨by intros; subst_vars; rfl⟩ f g k

include PL in
theorem lift_precompose {Γ : Ctx} {hΓ : SupportedCtx Γ} {X Y : O}
    {a : Ty} (ha : Supported a) (ρ : Environment T P H B hΓ X) (g : Y ⟶ X) :
    (liftEnvironment (hΓ := hΓ) ha (fun v => g ≫ ρ v) : Environment T P H B (supported_cons ha hΓ) (P.prod Y (Object T P H B a ha))) =
      (fun {b} (v : Var (a :: Γ) b) => P.pair (P.fst ≫ g) P.snd ≫ liftEnvironment (hΓ := hΓ) ha ρ v) := by
  funext b v
  cases v with
  | here => exact (PL.snd_pair _ _).symm
  | there v =>
    change P.fst ≫ g ≫ ρ v = P.pair (P.fst ≫ g) P.snd ≫ P.fst ≫ ρ v
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun k => k ≫ ρ v) (PL.fst_pair (P.fst ≫ g) P.snd).symm).trans
        (Category.assoc _ _ _))

include TL PL HL in
theorem interpret_natural {Γ a} (hΓ : SupportedCtx Γ) (ha : Supported a)
    {t : Term Prim Γ a} (h : Admitted t) {X Y : O}
    (ρ : Environment T P H B hΓ X) (g : Y ⟶ X) :
    interpret meaning hΓ ha h (fun v => g ≫ ρ v) = g ≫ interpret meaning hΓ ha h ρ := by
  induction h generalizing X Y with
  | var v => rfl
  | unit => exact (TL.unique _).symm
  | pair ht hs it is =>
    exact (congrArg₂ P.pair (it hΓ ha.1 ρ g) (is hΓ ha.2 ρ g)).trans
      (pair_comp PL _ _ g).symm
  | fst hb ht it =>
    change interpret meaning hΓ (.prod ha hb) ht _ ≫ P.fst = _
    rw [it hΓ (.prod ha hb) ρ g, Category.assoc]; rfl
  | snd hb ht it =>
    change interpret meaning hΓ (.prod hb ha) ht _ ≫ P.snd = _
    rw [it hΓ (.prod hb ha) ρ g, Category.assoc]; rfl
  | lam ht it =>
    change H.curry (interpret meaning _ ha.2 ht (liftEnvironment (hΓ := hΓ) ha.1 _)) = _
    rw [lift_precompose PL, it]
    exact HL.natural _ _
  | app hb ht hs it is =>
    change P.pair (interpret meaning hΓ (.arr hb ha) ht _) (interpret meaning hΓ hb hs _) ≫ H.evaluation = _
    rw [it hΓ (.arr hb ha) ρ g, is hΓ hb ρ g, ← pair_comp PL, Category.assoc]; rfl
  | letE hb ht hs it is =>
    change interpret meaning _ ha hs (extendEnvironment (hΓ := hΓ) _ (interpret meaning hΓ hb ht _)) = _
    rw [it hΓ hb ρ g]
    have e : (extendEnvironment (hΓ := hΓ) (fun v => g ≫ ρ v) (g ≫ interpret meaning hΓ hb ht ρ) : Environment T P H B (supported_cons hb hΓ) Y) =
        (fun {b} (v : Var (_ :: _) b) => g ≫ extendEnvironment (hΓ := hΓ) ρ (interpret meaning hΓ hb ht ρ) v) := by
      funext b v; cases v <;> rfl
    rw [e, is]; rfl
  | prim p hb ht it =>
    change interpret meaning hΓ hb ht _ ≫ meaning p = _
    rw [it hΓ hb ρ g, Category.assoc]; rfl

theorem interpret_rename {Γ a} (hΓ : SupportedCtx Γ) (ha : Supported a)
    {t : Term Prim Γ a} (h : Admitted t) {Δ} (hΔ : SupportedCtx Δ)
    (r : Term.Ren Γ Δ) {X : O} (ρ : Environment T P H B hΓ X)
    (τ : Environment T P H B hΔ X) (hr : ∀ {b} (v : Var Γ b), τ (r v) = ρ v) :
    interpret meaning hΔ ha (h.rename r) τ = interpret meaning hΓ ha h ρ := by
  induction h generalizing Δ X with
  | var v => exact hr v
  | unit => rfl
  | pair ht hs it is => exact congrArg₂ P.pair (it hΓ ha.1 hΔ r ρ τ hr) (is hΓ ha.2 hΔ r ρ τ hr)
  | fst hb ht it => exact congrArg (fun k => k ≫ P.fst) (it hΓ (.prod ha hb) hΔ r ρ τ hr)
  | snd hb ht it => exact congrArg (fun k => k ≫ P.snd) (it hΓ (.prod hb ha) hΔ r ρ τ hr)
  | lam ht it =>
    apply congrArg H.curry
    apply it (supported_cons ha.1 hΓ) ha.2 (supported_cons ha.1 hΔ) (Term.liftRen r)
      (liftEnvironment (hΓ := hΓ) ha.1 ρ) (liftEnvironment (hΓ := hΔ) ha.1 τ)
    intro b v
    cases v with
    | here => rfl
    | there v => exact congrArg (fun k => P.fst ≫ k) (hr v)
  | app hb ht hs it is =>
    exact congrArg (fun k => k ≫ H.evaluation)
      (congrArg₂ P.pair (it hΓ (.arr hb ha) hΔ r ρ τ hr) (is hΓ hb hΔ r ρ τ hr))
  | letE hb ht hs it is =>
    apply is (supported_cons hb hΓ) ha (supported_cons hb hΔ) (Term.liftRen r)
      (extendEnvironment (hΓ := hΓ) ρ (interpret meaning hΓ hb ht ρ))
      (extendEnvironment (hΓ := hΔ) τ (interpret meaning hΔ hb (ht.rename r) τ))
    intro b v
    cases v with
    | here => exact it hΓ hb hΔ r ρ τ hr
    | there v => exact hr v
  | prim p hb ht it => exact congrArg (fun k => k ≫ meaning p) (it hΓ hb hΔ r ρ τ hr)

include TL PL HL in
/-- Weakening changes the environment by its first projection. -/
theorem interpret_weaken {Γ a b} (hΓ : SupportedCtx Γ) (ha : Supported a) (hb : Supported b)
    {t : Term Prim Γ a} (h : Admitted t) {X : O} (ρ : Environment T P H B hΓ X) :
    interpret meaning (supported_cons hb hΓ) ha (h.rename (fun v => .there v))
      (liftEnvironment (hΓ := hΓ) hb ρ) = P.fst ≫ interpret meaning hΓ ha h ρ :=
  (interpret_rename meaning hΓ ha h (supported_cons hb hΓ) (fun v => .there v)
    (fun v => P.fst ≫ ρ v) (liftEnvironment (hΓ := hΓ) hb ρ) (fun _ => rfl)).trans
      (interpret_natural meaning TL PL HL hΓ ha h ρ P.fst)

include TL PL HL in
theorem interpret_subst {Γ a} (hΓ : SupportedCtx Γ) (ha : Supported a)
    {t : Term Prim Γ a} (h : Admitted t) {Δ} (hΔ : SupportedCtx Δ)
    (s : Term.Sub Prim Γ Δ) (hs : ∀ {b} (v : Var Γ b), Admitted (s v))
    {X : O} (ρ : Environment T P H B hΓ X) (τ : Environment T P H B hΔ X)
    (he : ∀ {b} (v : Var Γ b), interpret meaning hΔ (supported_var v hΓ) (hs v) τ = ρ v) :
    interpret meaning hΔ ha (h.subst s hs) τ = interpret meaning hΓ ha h ρ := by
  induction h generalizing Δ X with
  | var v => exact he v
  | unit => rfl
  | pair ht hu it iu => exact congrArg₂ P.pair (it hΓ ha.1 hΔ s hs ρ τ he) (iu hΓ ha.2 hΔ s hs ρ τ he)
  | fst hb ht it => exact congrArg (fun k => k ≫ P.fst) (it hΓ (.prod ha hb) hΔ s hs ρ τ he)
  | snd hb ht it => exact congrArg (fun k => k ≫ P.snd) (it hΓ (.prod hb ha) hΔ s hs ρ τ he)
  | lam ht it =>
    apply congrArg H.curry
    apply it (supported_cons ha.1 hΓ) ha.2 (supported_cons ha.1 hΔ) (Term.liftSub s) _
      (liftEnvironment (hΓ := hΓ) ha.1 ρ) (liftEnvironment (hΓ := hΔ) ha.1 τ)
    intro b v
    cases v with
    | here => rfl
    | there v =>
      exact (interpret_weaken meaning TL PL HL hΔ (supported_var v hΓ) ha.1 (hs v) τ).trans
        (congrArg (fun k => P.fst ≫ k) (he v))
  | app hb ht hu it iu =>
    exact congrArg (fun k => k ≫ H.evaluation)
      (congrArg₂ P.pair (it hΓ (.arr hb ha) hΔ s hs ρ τ he) (iu hΓ hb hΔ s hs ρ τ he))
  | letE hb ht hu it iu =>
    apply iu (supported_cons hb hΓ) ha (supported_cons hb hΔ) (Term.liftSub s) _
      (extendEnvironment (hΓ := hΓ) ρ (interpret meaning hΓ hb ht ρ))
      (extendEnvironment (hΓ := hΔ) τ (interpret meaning hΔ hb (ht.subst s hs) τ))
    intro b v
    cases v with
    | here => exact it hΓ hb hΔ s hs ρ τ he
    | there v =>
      exact (interpret_rename meaning hΔ (supported_var v hΓ) (hs v) (supported_cons hb hΔ)
        (fun w => .there w) τ
        (extendEnvironment (hΓ := hΔ) τ (interpret meaning hΔ hb (ht.subst s hs) τ))
        (fun _ => rfl)).trans (he v)
  | prim p hb ht it => exact congrArg (fun k => k ≫ meaning p) (it hΓ hb hΔ s hs ρ τ he)

include PL in
theorem pair_first {X A D : O} (f : X ⟶ A) (g : X ⟶ D) : P.pair f g ≫ P.fst = f := PL.fst_pair f g
include PL in
theorem pair_second {X A D : O} (f : X ⟶ A) (g : X ⟶ D) : P.pair f g ≫ P.snd = g := PL.snd_pair f g

include PL HL in
theorem apply_beta {X A D : O} (f : P.prod X A ⟶ D) (x : X ⟶ A) :
    P.pair (H.curry f) x ≫ H.evaluation = P.pair (𝟙 X) x ≫ f := by
  have e := congrArg (fun k => P.pair (𝟙 X) x ≫ k) (HL.beta f)
  dsimp [ClosedOps.uncurry, ofCategory] at e
  have h : P.pair (𝟙 X) x ≫ P.pair (P.fst ≫ H.curry f) P.snd = P.pair (H.curry f) x := by
    rw [pair_comp PL]
    simp only [← Category.assoc, pair_first PL, pair_second PL, Category.id_comp]
  rw [← Category.assoc, h] at e
  exact e

include TL PL HL in
theorem interpret_beta {Γ a b} (hΓ : SupportedCtx Γ) (ha : Supported a) (hb : Supported b)
    {t : Term Prim (a :: Γ) b} (h : Admitted t) {X : O}
    (ρ : Environment T P H B hΓ X) (x : X ⟶ Object T P H B a ha) :
    P.pair (H.curry (interpret meaning (supported_cons ha hΓ) hb h (liftEnvironment (hΓ := hΓ) ha ρ))) x ≫
      H.evaluation = interpret meaning (supported_cons ha hΓ) hb h (extendEnvironment (hΓ := hΓ) ρ x) := by
  rw [apply_beta PL HL]
  have e := interpret_natural meaning TL PL HL (supported_cons ha hΓ) hb h
    (liftEnvironment (hΓ := hΓ) ha ρ) (P.pair (𝟙 X) x)
  have he : (fun {b} (v : Var (a :: Γ) b) => P.pair (𝟙 X) x ≫ liftEnvironment (hΓ := hΓ) ha ρ v) =
      (extendEnvironment (hΓ := hΓ) ρ x : Environment T P H B (supported_cons ha hΓ) X) := by
    funext b v
    cases v with
    | here => exact pair_second PL _ _
    | there v =>
      change P.pair (𝟙 X) x ≫ P.fst ≫ ρ v = ρ v
      rw [← Category.assoc, pair_first PL, Category.id_comp]
  rw [he] at e
  exact e.symm

def contextEnvironment {Γ : Ctx} (hΓ : SupportedCtx Γ) :
    Environment T P H B hΓ (Object T P H B (context Γ) (supported_context hΓ)) :=
  fun v => compileVar (closed T P H B meaning) hΓ (supported_var v hΓ) v

theorem lift_contextEnvironment {Γ : Ctx} (hΓ : SupportedCtx Γ) {a : Ty} (ha : Supported a) :
    (liftEnvironment (hΓ := hΓ) ha (contextEnvironment meaning hΓ) :
      Environment T P H B (supported_cons ha hΓ) (Object T P H B (context (a :: Γ)) (supported_context (supported_cons ha hΓ)))) =
    (fun {b} (v : Var (a :: Γ) b) => contextEnvironment meaning (supported_cons ha hΓ) v) := by
  funext b v
  cases v <;> rfl

include TL PL HL in
theorem interpret_compile {Γ a} (hΓ : SupportedCtx Γ) (ha : Supported a)
    {t : Term Prim Γ a} (h : Admitted t) :
    interpret meaning hΓ ha h (contextEnvironment meaning hΓ) = compile (closed T P H B meaning) hΓ ha h := by
  induction h with
  | var v => rfl
  | unit => rfl
  | pair ht hu it iu => exact congrArg₂ P.pair (it hΓ ha.1) (iu hΓ ha.2)
  | fst hb ht it => exact congrArg (fun k => k ≫ P.fst) (it hΓ (.prod ha hb))
  | snd hb ht it => exact congrArg (fun k => k ≫ P.snd) (it hΓ (.prod hb ha))
  | lam ht it =>
    change H.curry (interpret meaning _ ha.2 ht (liftEnvironment (hΓ := hΓ) ha.1 (contextEnvironment meaning hΓ))) = _
    rw [lift_contextEnvironment]
    exact congrArg H.curry (it (supported_cons ha.1 hΓ) ha.2)
  | app hb ht hu it iu =>
    exact congrArg (fun k => k ≫ H.evaluation) (congrArg₂ P.pair (it hΓ (.arr hb ha)) (iu hΓ hb))
  | letE hb ht hu it iu =>
    let x := interpret meaning hΓ hb ht (contextEnvironment meaning hΓ)
    have he : (extendEnvironment (hΓ := hΓ) (contextEnvironment meaning hΓ) x :
        Environment T P H B (supported_cons hb hΓ) (Object T P H B (context _) (supported_context hΓ))) =
        (fun {c} (v : Var (_ :: _) c) => P.pair (𝟙 _) x ≫ contextEnvironment meaning (supported_cons hb hΓ) v) := by
      funext c v
      cases v with
      | here => exact (pair_second PL _ _).symm
      | there v =>
        change contextEnvironment meaning hΓ v = P.pair (𝟙 _) x ≫ P.fst ≫ contextEnvironment meaning hΓ v
        rw [← Category.assoc, pair_first PL, Category.id_comp]
    change interpret meaning _ ha hu (extendEnvironment (hΓ := hΓ) (contextEnvironment meaning hΓ) x) = _
    rw [he, interpret_natural meaning TL PL HL]
    exact congrArg₂ (fun f g => f ≫ g) (congrArg (P.pair (𝟙 _)) (it hΓ hb)) (iu (supported_cons hb hΓ) ha)
  | prim p hb ht it => exact congrArg (fun k => k ≫ meaning p) (it hΓ hb)

end SquareKit.AmbientCompiler
