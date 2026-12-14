import Families
import Applications.Stack.Traversal

/-! Two counted loops run a complete draft, including the empty one. -/
namespace Weaving.Wedge
open FirstOrderCompiler FirstOrderCompiler.Display
namespace Target
open StackMachine.Traversal

variable {Γ Δ : Ctx} {G : Display Op Γ} {D : Display Op Δ} {A : Type}

def query (w : Wedge G) := table w.height width w.cells.body

def program (w : Wedge G) := build meaning (query w)

def output (w : Wedge G) (x : Point meaning G) : Array (Array Nat) :=
  (StackMachine.Traversal.execute meaning (program w) x.val).1

theorem output_eq (w : Wedge G) (x : Point meaning G) :
    output w x = Array.ofFn (fun i : Fin (eval meaning w.height x.val) =>
      Array.ofFn fun j : Fin (i.val + 1) => (w.cells.read (w.atCell x i j)).val) :=
  render_eq meaning w.height width w.cells.body x.val

theorem read (w : Wedge G) (x : Point meaning G) (i j : Nat) :
    ((output w x)[i]?.bind fun row => row[j]?) =
      if i < eval meaning w.height x.val ∧ j < i + 1
      then some (eval meaning w.body ((x.val, i), j) % 2) else none :=
  StackMachine.Traversal.lookup meaning w.height width w.cells.body x.val i j

theorem reindex_output (w : Wedge G) (s : Map meaning D G) (x : Point meaning D) :
    output (w.reindex s) x = output w (s.act x) :=
  StackMachine.Traversal.reindex meaning s.raw (query w) x.val

/-- Apply a display convention to complete results for comparison with
the frozen host implementation. -/
def present (m : Nat → A) (a : Array (Array Nat)) :=
  a.toList.map fun row => row.toList.map m

theorem same (m : Nat → A) (w : Wedge G) (x : Point meaning G) :
    present m (output w x) = rows (Wedge.execute (fun i => m i.val) w x) := by
  rw [present, output_eq, rows, execute_eq]
  simp only [Array.toList_ofFn, List.map_ofFn, Function.comp_def]
  rfl

example : output sample (point 0) = #[] := by decide
example : present (· == 0) (output forward (point 1)) =
    [[false], [true, false], [false, true, false]] := by decide
example : present (fun i => if i = 1 then none else some ()) (output reverse (point 1)) =
    [[some ()], [none, some ()], [some (), none, some ()], [none, some (), none, some ()]] := by
  decide

example :
    let repairAt := fun w : Wedge input => (output (w.reindex (shift.comp twice)) (point 1))[2]?.bind
      fun row => row[1]?
    repairAt ⟨.var .here, .var (.there .here)⟩ = some 0 ∧
      repairAt ⟨.var .here, .var .here⟩ = some 1 := by decide

def cellsAt (h : Nat) := StackMachine.Traversal.entries h (fun i => i+1)

theorem space (w : Wedge G) (x : Point meaning G) :
    (output w x).size = eval meaning w.height x.val ∧
    occupied (output w x) = cellsAt (eval meaning w.height x.val) :=
  storage meaning w.height width w.cells.body x.val

theorem cells_more (h : Nat) : cellsAt (h+1) = cellsAt h + (h+1) := rfl

theorem triangle (h : Nat) : 2 * cellsAt h = h * (h+1) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [cells_more, Nat.mul_add, ih, Nat.succ_mul h (h+1+1), Nat.mul_succ h (h+1)]
    omega

def price (w : Wedge G) (x : Point meaning G) :=
  (StackMachine.Traversal.execute meaning (program w) x.val).2

/-- The earlier host calls the stack once for the height and once per
crossing. Its row width is a host calculation. -/
def hostPrice (w : Wedge G) (x : Point meaning G) :=
  calls (lower meaning w.height) +
    cellsAt (eval meaning w.height x.val) * calls (lower meaning w.cells.body)

theorem width_cost : calls (lower meaning (width (Γ := Γ))) = 2 := rfl

theorem price_eq (w : Wedge G) (x : Point meaning G) :
    price w x = hostPrice w x + eval meaning w.height x.val * 2 := by
  rw [price, program, query, table_calls, width_cost, hostPrice]
  rw [Nat.add_comm (eval meaning w.height x.val * 2), ← Nat.add_assoc]
  rfl

theorem orders (k : Nat) :
    output forward (point k) = output sample (point (k + k + 1)) ∧
    output reverse (point k) = output sample (point ((k+1) + (k+1))) := by
  rw [forward_eq, reverse_eq, reindex_output, reindex_output]
  exact ⟨rfl, rfl⟩

theorem sample_cost (k : Nat) : price sample (point k) = cellsAt k * 3 + k * 2 := by
  rw [price_eq]
  change 0 + cellsAt k * 3 + k * 2 = _
  rw [Nat.zero_add]

/-- A straight-line program can have a fixed number of primitive
dispatches only. This excludes matching the schedule, even if a single
primitive could encode the entire result in a number. -/
theorem no_fixed_schedule (p : StackMachine.Program Op (context [.base]) [] b []) :
    ¬ ∀ k, (dispatch meaning p (((), k), ())).2 = price sample (point k) := by
  intro h
  have a := h 0
  have b := h 1
  rw [dispatch_eq] at a b
  exact (by decide : price sample (point 0) ≠ price sample (point 1)) (a.symm.trans b)

example : footprint (program sample) = 38 := by decide
example : price forward (point 1) = 45 := by decide
example : price reverse (point 1) = 93 := by decide

end Weaving.Wedge.Target
