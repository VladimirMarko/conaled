import Applications.Stack.Traversal

/-! Optional tabulation of a periodic prefix of every triangular row. -/
namespace StackMachine.PeriodicRows
open FirstOrderCompiler FirstOrderCompiler.Traversal
open Term (Sub liftSub)

variable {P : Ty → Ty → Type} {Γ Δ : Ctx} {b : Ty} (op : Meaning P)

abbrev Cell (P : Ty → Ty → Type) (Γ : Ctx) := Term P (.base :: .base :: Γ)

def Periodic (cell : Cell P Γ b) (d : Nat) : Prop :=
  ∀ (ρ : Val Nat (context Γ)) (i j : Nat), j < i+1 →
    eval op cell ((ρ, i), j % (d+1)) = eval op cell ((ρ, i), j)

theorem periodic_subst {cell : Cell P Γ b} (ok : Periodic op cell d) (s : Sub P Γ Δ) :
    Periodic op (Term.subst (liftSub (liftSub s)) cell) d := by
  intro ρ i j h
  rw [Sub.eval_substitution, Sub.eval_substitution, Sub.pull_lift, Sub.pull_lift,
    Sub.pull_lift, Sub.pull_lift]
  exact ok _ _ _ h

/-- The period is d+1. The operation used for clipping the bound and
its law are required only when the sampler is used. -/
structure Sampler (cell : Cell P Γ b) where
  d : Nat
  clip : P .base .base
  cap : ∀ n : Nat, op clip n = min n (d+1)
  recover : Periodic op cell d

def Sampler.subst {cell : Cell P Γ b} (a : Sampler op cell) (s : Sub P Γ Δ) :
    Sampler op (Term.subst (liftSub (liftSub s)) cell) :=
  ⟨a.d, a.clip, a.cap, periodic_subst op a.recover s⟩

structure Store (α : Type) where
  period : Option Nat
  rows : Array (Array α)

/-- Charge the column check, the outer probe when reached, and on a
present row one inner probe plus a remainder only for sampled rows. -/
def Store.read (a : Store α) (i j : Nat) : Resources.Measured (Option α) Nat :=
  if j < i+1 then
    match a.rows[i]? with
    | none => (none, 2)
    | some row =>
      match a.period with
      | none => (row[j]?, 3)
      | some p => (row[j % p]?, 4)
  else (none, 1)

def Store.expand (a : Store α) : Array (Array (Option α)) :=
  Array.ofFn fun i : Fin a.rows.size =>
    Array.ofFn fun j : Fin (i.val+1) => (a.read i.val j.val).1

variable {op} {cell : Cell P Γ b}
variable (height : Term P Γ .base) (width : Term P (.base :: Γ) .base)
    (a : Option (Sampler op cell)) (ρ : Val Nat (context Γ))

def period : Option Nat := a.map (fun s => s.d+1)

def bound : Term P (.base :: Γ) .base :=
  match a with
  | none => width
  | some s => .prim s.clip width

def extent (i : Nat) : Nat :=
  match a with
  | none => i+1
  | some s => min (i+1) (s.d+1)

def materialize : Resources.Measured (Store (Val Nat b)) Nat :=
  let r := Traversal.execute op (Traversal.build op
    (Traversal.table height (bound width a) cell)) ρ
  (⟨period a, r.1⟩, r.2)

variable (tri : ∀ (ρ : Val Nat (context Γ)) (i : Nat), eval op width (ρ,i) = i+1)
include tri

theorem bound_eq (i : Nat) : eval op (bound width a) (ρ,i) = extent a i := by
  cases a with
  | none => exact tri _ _
  | some s =>
    rw [bound, eval, tri, s.cap]
    rfl

theorem occupied :
    (materialize height width a ρ).1.rows.size = eval op height ρ ∧
    Traversal.occupied (materialize height width a ρ).1.rows =
      Traversal.entries (eval op height ρ) (extent a) := by
  have h := Traversal.storage op height (bound width a) cell ρ
  refine ⟨h.1, h.2.trans ?_⟩
  exact Traversal.entries_congr _ (fun i _ => bound_eq width a ρ tri i)

theorem rows_eq :
    (materialize height width a ρ).1.rows =
      Array.ofFn fun i : Fin (eval op height ρ) =>
        Array.ofFn fun j : Fin (extent a i.val) => eval op cell ((ρ,i.val),j.val) := by
  have h := Traversal.render_eq op height (bound width a) cell ρ
  refine h.trans ?_
  congr 1
  funext i
  rw [bound_eq width a ρ tri]

theorem read_eq (i j : Nat) :
    (materialize height width a ρ).1.read i j =
      if j < i+1 then
        if i < eval op height ρ then
          (some (eval op cell ((ρ,i),j)), if a.isSome then 4 else 3)
        else (none, 2)
      else (none, 1) := by
  rw [Store.read, rows_eq height width a ρ tri]
  by_cases hj : j < i+1
  · rw [ite_eq_left hj, ite_eq_left hj]
    by_cases hi : i < eval op height ρ
    · rw [ite_eq_left hi, Array.getElem?_eq_getElem (by simpa using hi), Array.getElem_ofFn]
      have hp : (materialize height width a ρ).1.period = period a := rfl
      rw [hp]
      cases a with
      | none =>
        change (_, 3) = _
        rw [Array.getElem?_eq_getElem (by simpa [extent] using hj), Array.getElem_ofFn]
        rfl
      | some s =>
        have h : j % (s.d+1) < min (i+1) (s.d+1) :=
          Nat.lt_min.mpr ⟨Nat.lt_of_le_of_lt (Nat.mod_le _ _) hj, Nat.mod_lt _ (by omega)⟩
        change (_, 4) = _
        rw [Array.getElem?_eq_getElem (by simpa [extent] using h), Array.getElem_ofFn,
          s.recover ρ i j hj]
        rfl
    · rw [ite_eq_right hi, Array.getElem?_eq_none (by simp; omega)]
  · rw [ite_eq_right hj, ite_eq_right hj]

theorem expand_eq :
    (materialize height width a ρ).1.expand =
      Array.ofFn fun i : Fin (eval op height ρ) =>
        Array.ofFn fun j : Fin (i.val+1) => some (eval op cell ((ρ,i.val),j.val)) := by
  rw [Store.expand, (occupied height width a ρ tri).1]
  congr 1
  funext i
  congr 1
  funext j
  rw [read_eq height width a ρ tri, ite_eq_left j.isLt, ite_eq_left i.isLt]

theorem price :
    (materialize height width a ρ).2 =
      Traversal.calls (Traversal.lower op height) +
      (eval op height ρ * Traversal.calls (Traversal.lower op (bound width a)) +
       Traversal.entries (eval op height ρ) (extent a) *
         Traversal.calls (Traversal.lower op cell)) := by
  have h := Traversal.table_calls op height (bound width a) cell ρ
  have e : (fun i => eval op (bound width a) (ρ, i)) = extent a :=
    funext (bound_eq width a ρ tri)
  rw [e] at h
  exact h

theorem fallback :
    (materialize height width a ρ).1.expand =
      (materialize height width (op := op) (cell := cell) none ρ).1.expand := by
  rw [expand_eq height width a ρ tri, expand_eq height width none ρ tri]

theorem expand_subst (s : Sub P Γ Δ) (x : Val Nat (context Δ)) :
    (materialize (Term.subst s height) (Term.subst (liftSub s) width)
      (a.map (fun sample => sample.subst op s)) x).1.expand =
    (materialize height width a (Sub.pull op s x)).1.expand := by
  have hw : ∀ (τ : Val Nat (context Δ)) (i : Nat),
      eval op (Term.subst (liftSub s) width) (τ,i) = i+1 := by
    intro τ i
    rw [Sub.eval_substitution, Sub.pull_lift, tri]
  rw [expand_eq _ _ _ _ hw, expand_eq _ _ _ _ tri, Sub.eval_substitution op s height x]
  congr 1
  funext i
  congr 1
  funext j
  rw [Sub.eval_substitution, Sub.pull_lift, Sub.pull_lift]

end StackMachine.PeriodicRows
