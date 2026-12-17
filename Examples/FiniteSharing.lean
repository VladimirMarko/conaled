import Applications.Matroid.ColumnReduction
import Applications.Memoization.Representation
import Applications.Memoization.Stencil

/-! # Finite table observations and pure sharing controls -/
set_option autoImplicit false
set_option warningAsError true
namespace Examples.FiniteSharing
open Applications.Matroid Applications.Memoization
variable {r : ℕ}

/-- The executable table is Lean's array-backed Vector. -/
def table (r : ℕ) : Representation (Fin r) where
  Carrier α := Vector α r
  meaning α :=
    { toFun := Vector.get
      invFun := Vector.ofFn
      left_inv := by
        intro x
        ext i hi
        simp [Vector.get]
      right_inv := by
        intro x
        funext i
        simp [Vector.get]
        rfl }

theorem stencil_table {α : Type} (op : α → α → α) (next : Fin r → Fin r)
    (x : Fin r → α) (n : ℕ) :
    Stencil.stored op next x n = (table r).tabulate (Stencil.composed op next x n) := by
  apply (table r).ext
  intro i
  rw [Representation.lookup_tabulate]
  exact congrFun (Stencil.stored_eq op next x n) i

/-- Division in the binary field agrees with multiplication, including at zero.
The small native kernel can therefore use the operations on Fin 2. -/
theorem binary_trace {E : Type} (v : E → Fin r → Fin 2) (m : PivotScan.Mode) (xs : List E) :
    PivotScan.trace (· * ·) v m xs =
      ColumnReduction.linearTrace (k := ZMod 2) v xs := by
  have h : (fun x y : Fin 2 => x * y) = (fun x y : ZMod 2 => x / y) := by
    change (fun x y : ZMod 2 => x * y) = _
    funext x y
    have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hc y with rfl | rfl <;> simp
  rw [h]
  exact ColumnReduction.trace_linear (k := ZMod 2) v m xs

theorem binary_vectorTrace {E : Type} (v : E → Fin r → Fin 2) (xs : List E) :
    PivotScan.vectorTrace (· * ·) v xs =
      ColumnReduction.linearTrace (k := ZMod 2) v xs :=
  (PivotScan.vectorTrace_eq _ _ _).trans (binary_trace v _ xs)

/-- Each leaf reads one input. Each internal node evaluates both children
and performs one arithmetic operation. No reuse is credited in this model. -/
structure Work where
  reads : ℕ
  arithmetic : ℕ
  deriving DecidableEq

def leaf : Work := ⟨1,0⟩
def node (a b : Work) : Work := ⟨a.reads + b.reads, a.arithmetic + b.arithmetic + 1⟩

local instance : Mul Work := ⟨node⟩
local instance : Sub Work := ⟨node⟩

/-- Interpret the actual composed update with operation counts, replaying
accepted rows newest first. The pivot column is itself an earlier residual. -/
def residualWork : List (Fin r) → (Fin r → Work) → Fin r → Work
  | [] => id
  | i :: is =>
    let f := residualWork is
    PivotScan.extend node .composed f (f (fun _ => leaf)) i

theorem pivot_work (rows : List (Fin r)) (j : Fin r) :
    let w := residualWork rows (fun _ => leaf) j
    w.reads = 4 ^ rows.length ∧ w.arithmetic + 1 = w.reads := by
  induction rows generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons i rows ih =>
    have hj := ih j
    have hi := ih i
    rw [residualWork]
    simp only [PivotScan.extend, List.length_cons, node, HSub.hSub, Sub.sub,
      HMul.hMul, Mul.mul]
    rw [pow_succ]
    dsimp only at hi hj
    constructor <;> omega

theorem stencil_work (next : Fin r → Fin r) (n : ℕ) (j : Fin r) :
    let w := Stencil.composed node next (fun _ => leaf) n j
    w.reads = 2 ^ n ∧ w.arithmetic + 1 = w.reads := by
  induction n generalizing j with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have hj := ih j
    have hi := ih (next j)
    simp only [Stencil.composed, Stencil.step, node, pow_succ]
    dsimp only at hi hj
    constructor <;> omega

/-- Source-level table schedule. The initial copy reads the input once.
Every stage builds one new vector, with its own per-stage scalar work. -/
structure Budget where
  sourceReads : ℕ
  arithmetic : ℕ
  vectors : ℕ
  entries : ℕ

def schedule (width perStage : ℕ) : ℕ → Budget
  | 0 => ⟨width,0,1,width⟩
  | n+1 =>
    let b := schedule width perStage n
    ⟨b.sourceReads,b.arithmetic + perStage,b.vectors+1,b.entries+width⟩

theorem schedule_eq (width perStage n : ℕ) :
    schedule width perStage n = ⟨width,n*perStage,n+1,(n+1)*width⟩ := by
  induction n with
  | zero => simp [schedule]
  | succ n ih => simp only [schedule, ih, Nat.succ_mul]

/-- The same depth and width favour opposite policies as demand changes. -/
theorem demand_reversal :
    let b := schedule 1024 1024 6
    2^6 < b.sourceReads ∧ 2^6-1 < b.arithmetic ∧
      b.sourceReads < 1024 * 2^6 ∧ b.arithmetic < 1024 * (2^6-1) := by decide

/-- A zero column, two different pivots and a repeated label. -/
def columns : Fin 3 → Fin 2 → Fin 2 := ![![0,0],![0,1],![1,1]]

theorem mixed :
    PivotScan.vectorTrace (· * ·) columns [0,1,1,2] = [(1,1),(2,0)] ∧
    PivotScan.trace (· * ·) columns .composed [0,1,1,2] = [(1,1),(2,0)] := by decide

theorem no_rows (xs : List (Fin 3)) :
    PivotScan.vectorTrace (· * ·) (fun _ : Fin 3 => fun _ : Fin 0 => (0 : Fin 2)) xs = [] := by
  rw [PivotScan.vectorTrace_eq, PivotScan.trace]
  have h : ∀ s : PivotScan.State (Fin 2) (Fin 3) 0, ∀ e,
      PivotScan.step (· * ·) (fun _ => fun _ => 0) .composed s e = s := fun _ _ => rfl
  simp [funext fun s => funext (h s)]

/-- Even the observed pair differs when the first read changes the state. -/
def tick : StateM ℕ ℕ := fun s => (s,s+1)

theorem cannot_share (s : ℕ) :
    (do let a ← tick; let b ← tick; pure (a,b) : StateM ℕ (ℕ × ℕ)).run' s ≠
    (do let a ← tick; pure (a,a) : StateM ℕ (ℕ × ℕ)).run' s := by
  change (s,s+1) ≠ (s,s)
  simp

end Examples.FiniteSharing
