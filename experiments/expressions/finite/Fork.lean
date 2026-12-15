import Positive

/-! At each terminal stage just one group of letters loses its second bit. -/

namespace Cut.Fork

abbrev Stage := Option Bool
abbrev Letter := Bool × Bool

def Later (w v : Stage) : Prop := w = none ∨ w = v

def view (w : Stage) (x : Letter) : Letter :=
  (x.1, if w = some x.1 then false else x.2)

def Apart (w : Stage) (x y : Letter) : Prop :=
  ∀ v, Later w v → view v x ≠ view v y

def Respects (w : Stage) (f : Letter → A) : Prop :=
  ∀ v, Later w v → ∀ a b, view v a = view v b → f a = f b

theorem stable_view {w v : Stage} (later : Later w v) {x y} (eq : view w x = view w y) :
    view v x = view v y := by
  rcases later with rfl | rfl
  · have h : view none = id := by funext a; simp [view]
    rw [h] at eq
    exact congrArg (view v) eq
  · exact eq

theorem observed (w : Stage) (x y : Letter) (h : Apart w x y) :
    ∃ f : Letter → Bool, Respects w f ∧ f x ≠ f y := by
  cases w with
  | none =>
    refine ⟨Prod.fst, fun _ _ _ _ e => by have h₁ := congrArg Prod.fst e; exact h₁, fun e => ?_⟩
    apply h (some x.1) (.inl rfl)
    simp [view, e]
  | some i =>
    refine ⟨fun z => decide (view (some i) x = view (some i) z), ?_, ?_⟩
    · intro v hv a b e
      rcases hv with he | he
      · contradiction
      · subst v; simp [e]
    · simp [h (some i) (.inr rfl)]

def l : Letter := (false, false)
def l' : Letter := (false, true)
def r : Letter := (true, false)
def r' : Letter := (true, true)

theorem unequal (v : Stage) : [view v l, view v r] ≠ [view v l', view v r'] := by
  cases v with
  | none => decide
  | some b => cases b <;> decide

theorem no_split : ¬ (Apart none l l' ∨ Apart none r r') := by
  rintro (h | h)
  · exact h (some false) (.inl rfl) rfl
  · exact h (some true) (.inl rfl) rfl

theorem invisible (f : Letter → A) (ok : Respects none f) : [f l, f r] = [f l', f r'] := by
  rw [ok (some false) (.inl rfl) l l' rfl, ok (some true) (.inl rfl) r r' rfl]

/-- A decision of equality at the root either certifies equality there
or rules it out at every extension. Thus transitions must reflect equality. -/
theorem reflect_root {A : Type} {B : Stage → Type} (send : (v : Stage) → A → B v)
    (decision : ∀ a b, a = b ∨ ∀ v, send v a ≠ send v b)
    {a b v} (h : send v a = send v b) : a = b :=
  (decision a b).resolve_right (fun ne => ne v h)

theorem no_counter {A : Type} [Semigroup A] {B : Stage → Type} (send : (v : Stage) → A → B v)
    (decision : ∀ a b, a = b ∨ ∀ v, send v a ≠ send v b)
    (f : Letter → A)
    (compatible : ∀ v a b, view v a = view v b → send v (f a) = send v (f b)) :
    f l * f r = f l' * f r' := by
  have h := invisible f (fun v _ a b e => reflect_root send decision (compatible v a b e))
  exact congrArg₂ (· * ·) (List.cons.inj h).1 (List.cons.inj (List.cons.inj h).2).1

#print axioms observed
#print axioms no_counter
end Cut.Fork
