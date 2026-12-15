import Examples.FiniteIndex

/-! Recover a term with an injection into a finite interval for each carrier. -/
namespace BoundedProbe.Numbered
open FirstOrderCompiler

abbrev Family := (A : Type) → [Monoid A] → Index A → A → (A → A) → A

def Law (r : Family) : Prop :=
  ∀ {A B : Type} [Monoid A] [Monoid B] (s : Index A) (t : Index B)
    (f : A →* B) (a : A) (b : A → A) (c : B → B),
    (∀ x, f (b x) = c (f x)) → f (r A s a b) = r B t (f a) c

def Runs (u : Code) (r : Family) := ∀ (A : Type) [Monoid A] (s : Index A) (a : A) (b : A → A),
  eval (ops b) u ((),a) = r A s a b

def inspect (r : Family) (n : Nat) : Cap n :=
  r (Cap n) (directory n) (Cap.clip n Word.generator) Cap.wrap

variable {A : Type} [Monoid A] (n : Nat) (a : A) (b : A → A)

theorem certified (r : Family) (h : Law r) (s : Index A)
    (v : {w : Word // w.size ≤ n}) (e : inspect r n = some v) :
    Word.read a b v.val = r A s a b := by
  let u := Index.pull (Subtype.val : reach n a b → _) Subtype.val_injective ((directory n).product s)
  let l := (MonoidHom.fst (Cap n) A).comp (reach n a b).subtype
  let k := (MonoidHom.snd (Cap n) A).comp (reach n a b).subtype
  let y := r _ u (start n a b) (step n a b)
  have hl : y.val.1 = inspect r n := h u _ l _ _ _ (fun _ => rfl)
  have hr : y.val.2 = r A s a b :=
    (h u s k (start n a b) (step n a b) b (fun _ => rfl)).trans (congrArg (fun x => r A s x b) (mul_one a))
  exact observed n a b id id v (fun _ e => e) y _ (hl.trans e) hr

theorem observes {r : Family} {t : Code} (h : Runs t r) :
    Cap.clip n (expand t) = inspect r n :=
  (on_cap t n).trans (h _ _ _ _)

def propose (r : Family) (k : Nat) : Option Code :=
  (show Option {x : Word // x.size ≤ k} from inspect r k).map (fun x => x.val.emit)

theorem accepts (r : Family) (h : Law r) {k : Nat} {t : Code}
    (e : propose r k = some t) : Runs t r := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp e
  intro B _ s a b
  exact (Word.correct a b _).trans (certified k a b r h s v hv)

theorem completes {r : Family} {t : Code} (h : Runs t r) :
    (propose r (expand t).size).isSome = true := by
  have e : inspect r (expand t).size = some ⟨expand t, le_rfl⟩ :=
    (observes _ h).symm.trans (dite_eq_left le_rfl)
  unfold propose
  rw [e]
  rfl

end BoundedProbe.Numbered
