import Examples.UnaryBody

namespace UnaryBody
open SquareKit.Author
variable {I V A B : Type}

def word : List (Option I) → {V : Type} → V → Raw (signature I) V
  | [], _, x => .var x
  | none :: w, _, x => .app (none : Option I) fun _ => word w (.inr x)
  | some j :: w, _, x => .app (some j) fun _ => word w (.inr x)

def probe (w : List (Option I)) : Raw (signature I) Empty :=
  .app (none : Option I) fun _ => word w (.inl (0 : Fin 1))

theorem eval_word (a : Model I A) (w : List (Option I)) (ρ : V → A) (x : V) :
    a.eval ρ (word w x) = a.run w (ρ x) := by
  induction w generalizing V with
  | nil => rfl
  | cons b w ih =>
    cases b with
    | none => exact congrArg a.inspect (funext fun i => ih (Sum.elim (fun _ : Fin 1 => i) ρ) (.inr x))
    | some j => exact congrArg (a.change j) (ih (Sum.elim Fin.elim0 ρ) (.inr x))

theorem eval_probe (a : Model I A) (w : List (Option I)) :
    a.eval Empty.elim (probe w) = a.inspect (a.run w) :=
  congrArg a.inspect (funext fun i =>
    eval_word a w (Sum.elim (fun _ : Fin 1 => i) Empty.elim) (.inl 0))

def Transfers (R : A → B → Prop) (a : Model I A) (b : Model I B) :=
  ∀ (V : Type) (ρ : V → A) (τ : V → B), (∀ v, R (ρ v) (τ v)) →
    ∀ t : Raw (signature I) V, R (a.eval ρ t) (b.eval τ t)

def Valid (R : A → B → Prop) (a : Model I A) (b : Model I B) (f : A → A) (g : B → B) :=
  (∀ x y, R x y → R (f x) (g y)) ∧ R (a.inspect f) (b.inspect g)

theorem transfers_iff (R : A → B → Prop) (a : Model I A) (b : Model I B) :
    Transfers R a b ↔ ∀ w, Valid R a b (a.run w) (b.run w) := by
  constructor
  · intro h w
    constructor
    · intro x y e
      simpa only [eval_word] using h Unit (fun _ => x) (fun _ => y) (fun _ => e) (word w ())
    · simpa only [eval_probe] using h Empty Empty.elim Empty.elim (fun v => v.elim) (probe w)
  · intro h V ρ τ e t
    rw [correct,correct b]
    rcases compile t with ⟨ops,(x|body)⟩
    · exact (h ops).1 _ _ (e x)
    · exact (h ops).1 _ _ (h body).2

end UnaryBody
