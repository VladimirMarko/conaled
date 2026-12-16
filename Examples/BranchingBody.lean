import Examples.UnaryBody

/-! One inspection binder with unary changes and ordered binary combinations. -/
namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps

set_option autoImplicit false
set_option warningAsError true

variable {I A B V W : Type}

inductive Symbol (I : Type)
  | change : I → Symbol I
  | binary
  | inspect
  deriving DecidableEq

def signature (I : Type) := bindingSignature (Symbol I)
  (fun s => match s with | .binary => 2 | _ => 1)
  (fun s _ => match s with | .inspect => 1 | _ => 0)

structure Model (I A : Type) extends UnaryBody.Model I A where
  combine : A → A → A

def Model.actions (a : Model I A) : ActionOn (signature I) A
  | .change i, f => a.change i (f (0 : Fin 1) Fin.elim0)
  | .binary, f => a.combine (f (0 : Fin 2) Fin.elim0) (f (1 : Fin 2) Fin.elim0)
  | .inspect, f => a.inspect fun x => f (0 : Fin 1) (fun _ => x)

abbrev Term (I V : Type) := Raw (signature I) V

def Model.eval (a : Model I A) (ρ : V → A) :=
  meaningOf (signature I) A a.actions V ρ

/-- Bound only nested inspections along a path. -/
def Fits : {V : Type} → Nat → Term I V → Prop
  | _, _, .var _ => True
  | _, k, .app s xs =>
    ∀ i, (signature I).binds s i ≤ k ∧ Fits (k - (signature I).binds s i) (xs i)

theorem rename (f : V → W) (t : Term I V) (k : Nat) :
    Fits k (Expr.rename f t) ↔ Fits k t := by
  induction t generalizing W k with
  | var => simp [Fits, Expr.rename]
  | app s xs ih => simp only [Fits, Expr.rename, ih]

variable (R : A → B → Prop) (a : Model I A) (b : Model I B)

abbrev Inputs := {x : A × B // R x.1 x.2}

def Preserves (k : Nat) :=
  ∀ (V : Type) (ρ : V → A) (τ : V → B), (∀ x, R (ρ x) (τ x)) →
    ∀ t : Term I V, Fits k t → R (a.eval ρ t) (b.eval τ t)

def Test (k : Nat) :=
  ∀ t : Term I (Inputs R), Fits k t →
    R (a.eval (fun x => x.val.1) t) (b.eval (fun x => x.val.2) t)

theorem test_iff (k : Nat) : Test R a b k ↔ Preserves R a b k := by
  constructor
  · intro h V ρ τ rel t ht
    let f : V → Inputs R := fun x => ⟨(ρ x, τ x), rel x⟩
    have e := h (Expr.rename f t) ((rename f t k).mpr ht)
    unfold Model.eval meaningOf at e
    rw [SquareKit.DependentPairJudgments.Contextual.Algebra.rename,
        SquareKit.DependentPairJudgments.Contextual.Algebra.rename] at e
    exact e
  · exact fun h => h (Inputs R) _ _ (fun x => x.property)

end Branching

namespace Branching
open SquareKit.Author SquareKit.DependentTheoryMaps
open SquareKit.DependentPairJudgments.Contextual

set_option autoImplicit false
set_option warningAsError true

variable {I A B V W X Y : Type}

abbrev Row (A B X Y : Type) := (X → A) × (Y → B)
abbrev Env (A B X Y V : Type) := V → Row A B X Y

/-- Each fresh variable reads the newest world coordinate. Old variables
ignore that coordinate, retaining access to every previous choice. -/
def lift (e : Env A B X Y V) : Env A B (A × X) (B × Y) (Extended 1 V)
  | .inl _ => (Prod.fst, Prod.fst)
  | .inr v => ((e v).1 ∘ Prod.snd, (e v).2 ∘ Prod.snd)

def skip (e : Env A B X Y V) : Env A B X Y (Extended 0 V) :=
  Sum.elim Fin.elim0 e

def change (i : I) (t : Term I V) : Term I V :=
  .app (Symbol.change i) fun _ => Expr.rename Sum.inr t

def branch (l r : Term I V) : Term I V :=
  .app (Symbol.binary : Symbol I) fun i =>
    Expr.rename Sum.inr (if i.val = 0 then l else r)

def bindOne (t : Term I (Extended 1 V)) : Term I V :=
  .app (Symbol.inspect : Symbol I) fun _ => t

variable (a : Model I A) (b : Model I B)

def read (e : Env A B X Y V) (t : Term I V) : Row A B X Y :=
  (fun x => a.eval (fun v => (e v).1 x) t, fun y => b.eval (fun v => (e v).2 y) t)

def unary (i : I) (r : Row A B X Y) : Row A B X Y :=
  (a.change i ∘ r.1, b.change i ∘ r.2)

def binary (l r : Row A B X Y) : Row A B X Y :=
  (fun x => a.combine (l.1 x) (r.1 x), fun y => b.combine (l.2 y) (r.2 y))

def observe (r : Row A B (A × X) (B × Y)) : Row A B X Y :=
  (fun x => a.inspect fun i => r.1 (i,x), fun y => b.inspect fun j => r.2 (j,y))

theorem read_rename (e : Env A B X Y W) (f : V → W) (t : Term I V) :
    read a b e (Expr.rename f t) = read a b (e ∘ f) t := by
  unfold read Model.eval meaningOf
  simp only [Algebra.rename, Function.comp_def]

theorem read_skip (e : Env A B X Y V) (t : Term I (Extended 0 V)) :
    read a b (skip e) t =
      (fun x => a.eval (Sum.elim Fin.elim0 (fun v => (e v).1 x)) t,
       fun y => b.eval (Sum.elim Fin.elim0 (fun v => (e v).2 y)) t) := by
  apply Prod.ext <;> funext z <;> unfold read <;> dsimp only
  · apply congrArg (fun ρ => a.eval ρ t)
    funext v
    cases v with
    | inl i => exact i.elim0
    | inr => rfl
  · apply congrArg (fun ρ => b.eval ρ t)
    funext v
    cases v with
    | inl i => exact i.elim0
    | inr => rfl

theorem read_change (e : Env A B X Y V) (i : I) (t : Term I V) :
    read a b e (change i t) = unary a b i (read a b e t) := by
  trans unary a b i (read a b (skip e) (Expr.rename Sum.inr t))
  · rw [read_skip]; rfl
  rw [read_rename]
  rfl

theorem read_branch (e : Env A B X Y V) (l r : Term I V) :
    read a b e (branch l r) = binary a b (read a b e l) (read a b e r) := by
  trans binary a b (read a b (skip e) (Expr.rename Sum.inr l))
    (read a b (skip e) (Expr.rename Sum.inr r))
  · rw [read_skip, read_skip]; rfl
  rw [read_rename, read_rename]
  rfl

theorem read_bind (e : Env A B X Y V) (t : Term I (Extended 1 V)) :
    read a b e (bindOne t) = observe a b (read a b (lift e) t) := by
  have l (x : X) (i : A) : (fun v => (lift e v).1 (i,x)) =
      Sum.elim (fun _ => i) (fun v => (e v).1 x) := by funext v; cases v <;> rfl
  have r (y : Y) (j : B) : (fun v => (lift e v).2 (j,y)) =
      Sum.elim (fun _ => j) (fun v => (e v).2 y) := by funext v; cases v <;> rfl
  unfold observe read
  simp only [l,r]
  rfl

end Branching
