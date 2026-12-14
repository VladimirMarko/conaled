import SquareKit.FirstOrderContext

/-! Interpret each primitive by a target term open in its argument.
Application is simultaneous capture-avoiding substitution. -/
namespace FirstOrderCompiler
open Term
variable {P Q R S : Ty → Ty → Type} {a b : Ty} {Γ Δ : Ctx}

abbrev Interpretation (P Q : Ty → Ty → Type) :=
  {a b : Ty} → P a b → Term Q [a] b

namespace Interpretation

def plug (body : Term Q [a] b) (arg : Term Q Γ a) : Term Q Γ b :=
  subst (Sub.pair Sub.terminal arg) body

theorem subst_plug (s : Sub Q Γ Δ) (body : Term Q [a] b) (arg : Term Q Γ a) :
    subst s (plug body arg) = plug body (subst s arg) := by
  unfold plug
  rw [subst_comp]
  congr 1
  funext c v
  cases v with
  | here => rfl
  | there v => nomatch v

theorem rename_plug (r : Ren Γ Δ) (body : Term Q [a] b) (arg : Term Q Γ a) :
    rename r (plug body arg) = plug body (rename r arg) := by
  simp only [← subst_rename_vars, subst_plug]

def translate (i : Interpretation P Q) {Γ : Ctx} {a : Ty} : Term P Γ a → Term Q Γ a
  | .var v => .var v
  | .unit => .unit
  | .pair x y => .pair (translate i x) (translate i y)
  | .fst x => .fst (translate i x)
  | .snd x => .snd (translate i x)
  | .letE x y => .letE (translate i x) (translate i y)
  | .prim p x => plug (i p) (translate i x)

variable (i : Interpretation P Q) (j : Interpretation Q R)

theorem translate_rename (r : Ren Γ Δ) (x : Term P Γ a) :
    translate i (rename r x) = rename r (translate i x) := by
  induction x generalizing Δ <;> simp_all only [translate, rename, rename_plug]

def onSub (s : Sub P Γ Δ) : Sub Q Γ Δ := fun v => translate i (s v)

theorem on_lift (s : Sub P Γ Δ) :
    @Eq (Sub Q (a :: Γ) (a :: Δ)) (onSub i (liftSub s)) (liftSub (onSub i s)) := by
  funext b v
  cases v with
  | here => rfl
  | there v => exact translate_rename i _ (s v)

theorem translate_subst (s : Sub P Γ Δ) (x : Term P Γ a) :
    translate i (subst s x) = subst (onSub i s) (translate i x) := by
  induction x generalizing Δ <;> simp_all only [translate, subst, subst_plug, on_lift] <;> rfl

theorem translate_plug (body : Term P [a] b) (arg : Term P Γ a) :
    translate i (plug body arg) = plug (translate i body) (translate i arg) := by
  unfold plug
  rw [translate_subst]
  congr 1
  funext c v
  cases v with
  | here => rfl
  | there v => nomatch v

def ident : Interpretation P P := fun p => .prim p (.var .here)

def compose : Interpretation P R := fun p => translate j (i p)

theorem translate_ident (x : Term P Γ a) : translate ident x = x := by
  induction x <;> simp_all only [translate, ident, plug, subst] <;> rfl

theorem translate_compose (x : Term P Γ a) :
    translate (compose i j) x = translate j (translate i x) := by
  induction x <;> simp_all only [translate, compose, translate_plug]

theorem ident_compose : @Eq (Interpretation P Q) (compose ident i) i := by
  funext a b p
  change plug (i p) (.var .here) = i p
  unfold plug
  have e : @Eq (Sub Q [a] [a]) (Sub.pair Sub.terminal (.var .here)) Sub.ident := by
    funext c v
    cases v with
    | here => rfl
    | there v => nomatch v
  rw [e, subst_ident]

theorem compose_ident : @Eq (Interpretation P Q) (compose i ident) i := by
  funext a b p
  exact translate_ident (i p)

theorem assoc (k : Interpretation R S) :
    @Eq (Interpretation P S) (compose (compose i j) k) (compose i (compose j k)) := by
  funext a b p
  exact (translate_compose j k (i p)).symm

variable {B : Type} (m : {a b : Ty} → Q a b → Val B a → Val B b)

def pull {a b : Ty} (p : P a b) (x : Val B a) : Val B b :=
  eval m (i p) ((), x)

theorem eval_translate (x : Term P Γ a) (ρ : Val B (context Γ)) :
    eval m (translate i x) ρ = eval (pull i m) x ρ := by
  induction x with
  | prim p x ih =>
    simp only [translate, plug, Sub.eval_substitution, Sub.pull_pair, eval, ih, pull]
  | _ => simp_all only [translate, eval]

/-- Compile the image on the evaluated argument. This route never substitutes
the computation of that argument into the image. -/
def target (K : Target Q) : Target P where
  Hom := K.Hom
  ident := K.ident
  comp := K.comp
  terminal := K.terminal
  fst := K.fst
  snd := K.snd
  pair := K.pair
  primitive p := K.comp (compile K (i p)) (K.pair K.terminal K.ident)

variable {m} {K : Target Q}

def sound (h : Sound B K m) : Sound B (target i K) (pull i m) where
  denote := h.denote
  ident := h.ident
  comp := h.comp
  terminal := h.terminal
  fst := h.fst
  snd := h.snd
  pair := h.pair
  primitive p x := by
    change h.denote (K.comp (compile K (i p)) (K.pair K.terminal K.ident)) x = _
    rw [h.comp, h.pair, h.terminal, h.ident]
    exact compile_sound K h (i p) ((), x)

theorem agree (h : Sound B K m) (x : Term P Γ a) (ρ : Val B (context Γ)) :
    h.denote (compile K (translate i x)) ρ = h.denote (compile (target i K) x) ρ :=
  ((compile_sound K h _ ρ).trans (eval_translate i m x ρ)).trans
    (compile_sound _ (sound i h) x ρ).symm

end Interpretation
end FirstOrderCompiler
