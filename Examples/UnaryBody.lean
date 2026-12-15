import Examples.VariantCheck

namespace UnaryBody
open SquareKit.Author
variable {I V A : Type}

def signature (I : Type) := bindingSignature (Option I) (fun _ => 1) fun
  | none, _ => 1
  | some _, _ => 0

structure Model (I A : Type) where
  change : I → A → A
  inspect : (A → A) → A

def Model.step (a : Model I A) : Option I → A → A
  | none => fun x => a.inspect (fun _ => x)
  | some i => a.change i

def Model.run (a : Model I A) (ops : List (Option I)) (x : A) := ops.foldr a.step x

def Model.actions (a : Model I A) : ActionOn (signature I) A
  | none, p => a.inspect (fun x => p (0 : Fin 1) (fun _ => x))
  | some i, p => a.change i (p (0 : Fin 1) Fin.elim0)

def Model.eval (a : Model I A) (ρ : V → A) :=
  meaningOf (signature I) A a.actions V ρ

/-- Below the nearest binder that captures the unique leaf is a word.
Each higher binder ignores its fresh variable. -/
structure Line (I V : Type) where
  outer : List (Option I)
  base : V ⊕ List (Option I)

def Line.wrap (s : Option I) (t : Line I (Fin ((signature I).binds s (0 : Fin 1)) ⊕ V)) : Line I V :=
  match s, t with
  | some _, ⟨_,.inl (.inl i)⟩ => Fin.elim0 i
  | none, ⟨ops,.inl (.inl _)⟩ => ⟨[], .inr ops⟩
  | some j, ⟨ops,.inl (.inr v)⟩ => ⟨some j :: ops,.inl v⟩
  | some j, ⟨ops,.inr body⟩ => ⟨some j :: ops,.inr body⟩
  | none, ⟨ops,.inl (.inr v)⟩ => ⟨none :: ops,.inl v⟩
  | none, ⟨ops,.inr body⟩ => ⟨none :: ops,.inr body⟩

def compile : {V : Type} → Raw (signature I) V → Line I V
  | _, .var v => ⟨[],.inl v⟩
  | _, .app s xs => Line.wrap s (compile (xs (0 : Fin 1)))

def Line.eval (a : Model I A) (ρ : V → A) (l : Line I V) :=
  a.run l.outer (l.base.elim ρ (fun ops => a.inspect (a.run ops)))

theorem correct (a : Model I A) (t : Raw (signature I) V) (ρ : V → A) :
    a.eval ρ t = (compile t).eval a ρ := by
  induction t with
  | var => rfl
  | app s xs ih =>
    change Option I at s
    cases s with
    | some j =>
      change a.change j (a.eval (Sum.elim Fin.elim0 ρ) (xs (0 : Fin 1))) = _
      refine (congrArg (a.change j) (ih (0 : Fin 1) (Sum.elim Fin.elim0 ρ))).trans ?_
      simp only [compile]
      rcases compile (xs (0 : Fin 1)) with ⟨ops,((i|v)|body)⟩
      · exact Fin.elim0 i
      · rfl
      · rfl
    | none =>
      change a.inspect (fun x => a.eval (Sum.elim (fun _ => x) ρ) (xs (0 : Fin 1))) = _
      refine (congrArg a.inspect (funext fun x => ih (0 : Fin 1) (Sum.elim (fun _ => x) ρ))).trans ?_
      simp only [compile]
      rcases compile (xs (0 : Fin 1)) with ⟨ops,((i|v)|body)⟩ <;> rfl

end UnaryBody
