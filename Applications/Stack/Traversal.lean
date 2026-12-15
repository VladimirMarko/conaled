import Applications.Stack.Measured
import SquareKit.FirstOrderTraversal

/-! Counted collection around unchanged stack programs. Only a bound
or an output expression can invoke primitives. -/
namespace StackMachine.Traversal
open FirstOrderCompiler FirstOrderCompiler.Traversal
open Resources (Measured)

variable {P : Ty → Ty → Type} {Γ Δ : Ctx} {b : Ty} {n : Nat}

abbrev Block (P : Ty → Ty → Type) (Γ : Ctx) (b : Ty) :=
  Program P (context Γ) [] b []

abbrev Code (P : Ty → Ty → Type) := Plan (Block P)

def charge : Instr P a s c t → Nat
  | .primitive _ => 1
  | _ => 0

def calls : Program P a s c t → Nat
  | .nil => 0
  | .cons i p => charge i + calls p

section Dispatch
variable {B : Type} (op : {i j : Ty} → P i j → Val B i → Val B j)

/-- Count only primitive dispatches. The ordinary measured runner also
charges the structural instructions. -/
def dispatch : Program P a s c t → Val B a × Stack B s →
    Measured (Val B c × Stack B t) Nat
  | .nil, x => (x, 0)
  | .cons i p, x =>
    let r := dispatch p (runInstr op i x)
    (r.1, charge i + r.2)

theorem dispatch_eq (p : Program P a s c t) (x : Val B a × Stack B s) :
    dispatch op p x = (run op p x, calls p) := by
  induction p with
  | nil => rfl
  | cons i p ih => rw [dispatch, ih]; rfl

end Dispatch

variable (op : Meaning P)

def lower (u : Term P Γ b) : Block P Γ b :=
  (compile (target P op) u).code []

def build (q : Query P Γ b n) : Code P Γ b n := q.map (lower op)

/-- Ascending indices, one evaluation and one push per iteration. -/
def batch (n : Nat) (body : Nat → Measured α Nat) : Measured (Array α) Nat :=
  n.fold (fun i _ r =>
    let v := body i
    (r.1.push v.1, r.2 + v.2)) (#[], 0)

theorem batch_values (n : Nat) (body : Nat → Measured α Nat) :
    (batch n body).1 = Array.ofFn (fun i : Fin n => (body i.val).1) := by
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    rw [Array.ofFn_succ]
    change (batch n body).1.push (body n).1 = _
    rw [ih]
    rfl

theorem batch_more (n : Nat) (body : Nat → Measured α Nat) :
    (batch (n+1) body).2 = (batch n body).2 + (body n).2 := rfl

def execute : {Γ : Ctx} → {n : Nat} → Code P Γ b n → Val Nat (context Γ) →
    Measured (Values b n) Nat
  | _, _, .emit p, ρ =>
    let r := dispatch op p (ρ, ())
    (r.1.1, r.2)
  | _, _, .collect p sub, ρ =>
    let bound := dispatch op p (ρ, ())
    let rows := batch bound.1.1 (fun i => execute sub (ρ, i))
    (rows.1, bound.2 + rows.2)

theorem dispatch_lower (u : Term P Γ b) (ρ : Val Nat (context Γ)) :
    dispatch op (lower op u) (ρ, ()) = ((eval op u ρ, ()), calls (lower op u)) := by
  rw [dispatch_eq, lower, compile_correct]

theorem correct (q : Query P Γ b n) (ρ : Val Nat (context Γ)) :
    (execute op (build op q) ρ).1 = denote op q ρ := by
  induction q with
  | emit => rw [build, Plan.map, execute, dispatch_lower, denote]
  | collect p sub ih =>
    rw [build, Plan.map, execute, dispatch_lower, denote]
    dsimp only
    rw [batch_values]
    congr 1
    funext i
    exact ih _

theorem reindex (s : Term.Sub P Γ Δ) (q : Query P Γ b n) (ρ : Val Nat (context Δ)) :
    (execute op (build op (subst s q)) ρ).1 =
      (execute op (build op q) (Term.Sub.pull op s ρ)).1 := by
  rw [correct, correct, denote_subst]

/-- Count the materialized entries, independently of the crossing expression. -/
def entries (n : Nat) (width : Nat → Nat) :=
  n.fold (fun i _ acc => acc + width i) 0

theorem batch_constant (n : Nat) (body : Nat → Measured α Nat)
    (h : ∀ i, (body i).2 = c) : (batch n body).2 = n * c := by
  induction n with
  | zero => simp [batch]
  | succ n ih => rw [batch_more, ih, h, Nat.succ_mul]

theorem batch_rows (n : Nat) (width : Nat → Nat) (body : Nat → Measured α Nat)
    (h : ∀ i, (body i).2 = r + width i * c) :
    (batch n body).2 = n*r + entries n width * c := by
  induction n with
  | zero => simp [batch, entries]
  | succ n ih =>
    have e : entries (n+1) width = entries n width + width n := rfl
    rw [batch_more, ih, h, Nat.succ_mul, e, Nat.add_mul]
    omega

variable (height : Term P Γ .base) (width : Term P (.base :: Γ) .base)
    (cell : Term P (.base :: .base :: Γ) b) (ρ : Val Nat (context Γ))

def table : Query P Γ b 2 := .collect height (.collect width (.emit cell))

def render : Array (Array (Val Nat b)) :=
  (execute op (build op (table height width cell)) ρ).1

theorem render_eq :
    render op height width cell ρ =
      Array.ofFn fun i : Fin (eval op height ρ) =>
        Array.ofFn fun j : Fin (eval op width (ρ, i.val)) => eval op cell ((ρ, i.val), j.val) := by
  rw [render, correct]
  rfl

theorem lookup (i j : Nat) :
    ((render op height width cell ρ)[i]?.bind fun row => row[j]?) =
      if i < eval op height ρ ∧ j < eval op width (ρ, i)
      then some (eval op cell ((ρ, i), j)) else none := by
  rw [render_eq]
  by_cases hi : i < eval op height ρ
  · rw [Array.getElem?_eq_getElem (by simpa using hi)]
    simp only [Array.getElem_ofFn, Option.bind_some, hi, true_and]
    split
    · rw [Array.getElem?_eq_getElem (by simpa), Array.getElem_ofFn]
    · rw [Array.getElem?_eq_none (by simp; omega)]
  · rw [Array.getElem?_eq_none (by simp; omega)]
    simp [hi]

theorem table_calls :
    (execute op (build op (table height width cell)) ρ).2 =
      calls (lower op height) + (eval op height ρ * calls (lower op width) +
        entries (eval op height ρ) (fun i => eval op width (ρ, i)) * calls (lower op cell)) := by
  rw [table, build, Plan.map, execute, dispatch_lower]
  apply congrArg (_ + ·)
  apply batch_rows
  intro i
  rw [Plan.map, execute, dispatch_lower]
  apply congrArg (_ + ·)
  apply batch_constant
  intro j
  rw [Plan.map, execute, dispatch_lower]

/-- Count the occupied inner array slots. No assumption on capacity or
the physical representation of each entry. -/
def occupied (a : Array (Array α)) : Nat :=
  entries a.size (fun i => (a[i]?.getD #[]).size)

theorem entries_congr (n : Nat) {f g : Nat → Nat} (eq : ∀ i, i < n → f i = g i) :
    entries n f = entries n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change entries n f + f n = entries n g + g n
    rw [ih (fun i h => eq i (by omega)), eq n (by omega)]

theorem storage :
    (render op height width cell ρ).size = eval op height ρ ∧
    occupied (render op height width cell ρ) =
      entries (eval op height ρ) (fun i => eval op width (ρ, i)) := by
  rw [render_eq]
  constructor
  · exact Array.size_ofFn
  · rw [occupied, Array.size_ofFn]
    apply entries_congr
    intro i h
    rw [Array.getElem?_eq_getElem (by simpa using h)]
    simp

/-- Count one node per loop or emission and the instructions in its block. -/
def footprint : {Γ : Ctx} → {n : Nat} → Code P Γ b n → Nat
  | _, _, .emit p => 1 + p.instructions
  | _, _, .collect p rest => 1 + p.instructions + footprint rest

end StackMachine.Traversal
