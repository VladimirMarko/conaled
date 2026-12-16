import SquareKit.FirstOrderCompleteness

/-! Auxiliary semantics with extra unit values and product tags test the
two structural laws independently. A different family of repeated axioms
measures the strength of selecting evidence from validity. -/

namespace FirstOrderCompiler.Equation.Cartesian.Loose
open Term

abbrev Blank (_ _ : Ty) := Empty

structure Tags where
  point : Type
  pair : Type
  zero : point
  mark : pair

variable (k : Tags)

def Cell : Ty → Type
  | .base => Unit
  | .unit => k.point
  | .prod a b => (Cell a × Cell b) × k.pair

abbrev Env (Γ : Ctx) := {a : Ty} → Var Γ a → Cell k a

def extend (ρ : Env k Γ) (x : Cell k a) : Env k (a :: Γ)
  | _, .here => x
  | _, .there i => ρ i

def read : Term Blank Γ a → Env k Γ → Cell k a
  | .var i, ρ => ρ i
  | .prim p _, _ => nomatch p
  | .unit, _ => k.zero
  | .pair x y, ρ => ((read x ρ, read y ρ), k.mark)
  | .fst x, ρ => (read x ρ).1.1
  | .snd x, ρ => (read x ρ).1.2
  | .letE x y, ρ => read y (extend k ρ (read x ρ))

theorem ren (t : Term Blank Γ a) (s : Ren Γ Δ) (ρ : Env k Δ) :
    read k (rename s t) ρ = read k t (fun i => ρ (s i)) := by
  induction t generalizing Δ with
  | prim p => nomatch p
  | letE x y ix iy =>
    simp only [rename, read, ix, iy]
    congr 1
    funext _ i
    cases i <;> rfl
  | unit | var => rfl
  | pair _ _ ix iy => simp only [rename, read, ix, iy]; rfl
  | fst _ ix | snd _ ix => simp only [rename, read, ix]

theorem sub (t : Term Blank Γ a) (s : Sub Blank Γ Δ) (ρ : Env k Δ) :
    read k (subst s t) ρ = read k t (fun i => read k (s i) ρ) := by
  induction t generalizing Δ with
  | prim p => nomatch p
  | letE x y ix iy =>
    simp only [subst, read, ix, iy]
    congr 1
    funext _ i
    cases i with
    | here => rfl
    | there => exact ren k _ _ _
  | unit | var => rfl
  | pair _ _ ix iy => simp only [subst, read, ix, iy]; rfl
  | fst _ ix | snd _ ix => simp only [subst, read, ix]

theorem plug (x : Term Blank Γ a) (y : Term Blank (a :: Γ) b) (ρ : Env k Γ) :
    read k (subst (single x) y) ρ = read k y (extend k ρ (read k x ρ)) := by
  rw [sub]
  congr 1
  funext _ i
  cases i <;> rfl

def Respects (e : Equation Blank) : Prop := ∀ ρ : Env k e.ctx, read k e.lhs ρ = read k e.rhs ρ

theorem respects {I : Type} {A : I → Equation Blank} {e : Equation Blank}
    (h : ∀ i, Respects k (A i)) (p : Proof A e) : Respects k e := by
  induction p with
  | hyp z => nomatch z
  | rule r _ ih =>
    rcases r with ⟨_, _, s⟩
    cases s with
    | law i => exact h i
    | refl | fst | snd => exact fun _ => rfl
    | symm => exact fun ρ => (ih ⟨0, Nat.zero_lt_succ _⟩ ρ).symm
    | trans => exact fun ρ => (ih ⟨0, Nat.zero_lt_succ _⟩ ρ).trans (ih ⟨1, Nat.lt_succ_self 1⟩ ρ)
    | inst x y s =>
      intro ρ
      exact (sub k x s ρ).trans ((ih ⟨0, Nat.zero_lt_succ _⟩ _).trans (sub k y s ρ).symm)
    | use x y u =>
      intro ρ
      exact (plug k x u ρ).trans ((congrArg (fun z => read k u (extend k ρ z))
        (ih ⟨0, Nat.zero_lt_succ _⟩ ρ)).trans (plug k y u ρ).symm)
    | beta x y => exact fun ρ => (plug k x y ρ).symm

def pairs (ab : Ty × Ty) : Equation Blank := splitPair ab.1 ab.2

theorem need_point : ¬ Nonempty (Proof pairs point) := by
  rintro ⟨p⟩
  let t : Tags := ⟨Bool, Unit, false, ()⟩
  have h := respects t (fun _ _ => rfl) p
  have e : true = false := h (extend t (Γ := []) (a := .unit) (fun i => nomatch i) true)
  contradiction

def singleton (_ : Unit) : Equation Blank := point

theorem need_pair : ¬ Nonempty (Proof singleton (splitPair .base .base)) := by
  rintro ⟨p⟩
  let t : Tags := ⟨Unit, Bool, (), false⟩
  have h := respects t (fun _ _ => rfl) p
  have e : (((), ()), true) = (((), ()), false) :=
    h (extend t (Γ := []) (a := .prod .base .base) (fun i => nomatch i) (((), ()), true))
  contradiction

end FirstOrderCompiler.Equation.Cartesian.Loose

namespace FirstOrderCompiler.Equation.Cartesian.Loose
open Term

def collapse : Equation Blank := equate (Γ := [.base, .base]) (.var .here) (.var (.there .here))
def copies (I : Type) (_ : I) := collapse

def raw : Model (copies Empty) where
  carrier := Bool
  meaning := fun p => nomatch p
  valid i := nomatch i

theorem separates : ¬ Holds raw.meaning collapse := by
  intro h
  have e : false = true := h (((), true), false)
  contradiction

theorem mention {I : Type} (p : Proof (plus (copies I)) collapse) :
    (used p).filterMap Sum.getLeft? ≠ [] := by
  intro h
  have q : Nonempty (Proof (plus (copies Empty)) collapse) := by
    apply replay p
    rintro (i|j) m
    · have e : i ∈ (used p).filterMap Sum.getLeft? := List.mem_filterMap.mpr ⟨.inl i, m, rfl⟩
      simp [h] at e
    · cases j with
      | none => exact ⟨zero (.law (A := plus (copies Empty)) (.inr none))⟩
      | some ab => exact ⟨zero (.law (A := plus (copies Empty)) (.inr (some ab)))⟩
  exact separates ((complete _ _).mpr q raw)

def select {I : Type} (p : Proof (plus (copies I)) collapse) : I :=
  ((used p).filterMap Sum.getLeft?).head (mention p)

abbrev Selector := (I : Type) → (∀ m : Model (copies I), Holds m.meaning collapse) →
  Proof (plus (copies I)) collapse

def chooseSmall (f : Selector) (I : Type) (h : Nonempty I) : I :=
  select (f I (fun m => h.elim fun i => m.valid i))

end FirstOrderCompiler.Equation.Cartesian.Loose

namespace FirstOrderCompiler.Equation.Cartesian.Loose

def viaChoice (pick : (X : Type) → Nonempty X → X) : Selector :=
  fun _ h => pick _ ((complete _ _).mp h)

def chosen (b : Bool) (_ : Unit) :
    Proof (plus (copies Bool)) (image Interpretation.ident collapse) :=
  zero (.law (A := plus (copies Bool)) (.inl b))

def send (b : Bool) :=
  lift (A := plus (copies Unit)) Interpretation.ident
    (images (A := copies Unit) Interpretation.ident (chosen b))

def back (b : Bool) := recover Interpretation.ident (send b) (.inl ())

theorem back_trace (b : Bool) : used (back b) = [.inl b] := by rfl

theorem different : back false ≠ back true := by
  intro h
  have := congrArg used h
  rw [back_trace, back_trace] at this
  contradiction

theorem cannot_recover
    (f : (∀ m : Model (plus (copies Bool)), Holds m.meaning collapse) →
      Proof (plus (copies Bool)) collapse) :
    ¬ ∀ b, f (fun m => m.valid (.inl b)) = back b := by
  intro h
  exact different ((h false).symm.trans (h true))

end FirstOrderCompiler.Equation.Cartesian.Loose

namespace FirstOrderCompiler.Equation.Cartesian.Loose
open Term

private def input : Term Blank [.prod .unit .base] (.prod .unit .base) := .var .here

private def contract :
    Cert (plus (copies Empty)) (.letE input (.var .here)) (.pair .unit (.snd input)) :=
  chain (zero (.beta input (.var .here))) (rebuild input)

private theorem contraction_trace :
    used contract = [.inr (some (.unit, .base)), .inr none] := rfl

private theorem semantic_test :
    Nonempty (Cert (plus (copies Empty)) (.letE input (.var .here)) (.pair .unit (.snd input))) :=
  (complete (copies Empty) _).mp (fun _ _ => rfl)

end FirstOrderCompiler.Equation.Cartesian.Loose

namespace FirstOrderCompiler.Equation.Cartesian.Loose
open Representation

private theorem incomplete :
    ¬ Complete pairs ∧ ¬ Complete singleton :=
  ⟨fun h => need_point (criterion.mp h).1,
   fun h => need_pair ((criterion.mp h).2 .base .base)⟩

private theorem restriction (b : Bool) :
    Relative.Restricts (copies Unit) (copies Bool) Interpretation.ident :=
  (restricts_iff _).mpr (fun k => ⟨chosen b k⟩)

/-- Both quotient computations agree on the same binary input. -/
private theorem binary {P : Ty → Ty → Type} {I : Type} (A : I → Equation P)
    (p : P (.prod .base .base) .base) {Γ : Ctx} (x y : Carrier A Γ) :
    compareClasses A Γ (act A p (x,y)) =
      Relative.freeOp A p (compareClasses A Γ x, compareClasses A Γ y) :=
  compare_preserves A p (x,y)

end FirstOrderCompiler.Equation.Cartesian.Loose
