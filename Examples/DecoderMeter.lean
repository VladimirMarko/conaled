import Applications.Optimization.Choice.Selection
import Examples.DecoderSelection

/-! Retain the actual decoder layers. Measure all live table sizes,
including the initial table and the table after the last step. -/
namespace PacketTransfer
open Applications.Matroid SyndromeDecoder TrellisOrder Examples.MatroidBlockOrder

variable {E : Type} {r : Nat} (fee : E → Bit → Int)

def sizes : List (Layer E r) → List (Node E r) → List Nat
  | [],t => [t.length]
  | l :: ls,t => t.length :: sizes ls (step fee t l)

theorem charged (ls : List (Layer E r)) (t : List (Node E r)) :
    (counted fee ls t).2 = 2 * ((sizes fee ls t).dropLast.sum) := by
  induction ls generalizing t with
  | nil => rfl
  | cons l ls ih =>
    change (candidates fee l t).length + (counted fee ls (step fee t l)).2 =
      2 * (t.length :: sizes fee ls (step fee t l)).dropLast.sum
    rw [ih,candidates_length]
    cases ls <;> simp [sizes,Nat.mul_add]

abbrev Order := List (Fin 17)
abbrev Input := Fin 17 → Bit
abbrev Layers := List (Layer (Fin 17) 3)

def install (order : Order) : Layers := prepare p columns order

def applyLayers (ls : Layers) (y : Input) :=
  result p (run (disagreement y) ls)

theorem retained (order : Order) (ys : List Input) :
    ys.map (applyLayers (install order)) =
      ys.map fun y => decode p columns (disagreement y) order := rfl

theorem exact_retained (y : Input) (e : Fin 17 ≃ Fin 17) :
    OptimalWord columns (disagreement y) 0 (applyLayers (install (List.ofFn e)) y).get :=
  optimal p columns (disagreement y) e

def support (w : Vector Bit 17) := fixed.filter fun i => w.get i != 0

structure Receipt where
  widths : List Nat
  calls : Nat
  assignment : Order
  mismatches : Nat
  deriving DecidableEq, Repr

def record (ls : Layers) (y : Input) : Receipt :=
  let x := counted (disagreement y) ls [initial]
  let word := result p x.1
  ⟨sizes (disagreement y) ls [initial],x.2,support word,hammingDist word.get y⟩

def accepts (order : Order) (y : Input) (claim : Receipt) : Bool :=
  decide (record (install order) y = claim)

theorem replayed (order : Order) (y : Input) (claim : Receipt)
    (h : accepts order y claim) :
    claim.mismatches = hammingDist (decode p columns (disagreement y) order).get y ∧
    claim.assignment = support (decode p columns (disagreement y) order) ∧
      claim.calls = tests p columns (disagreement y) order ∧
      claim.calls = 2 * claim.widths.dropLast.sum := by
  obtain rfl := of_decide_eq_true h
  simp only [record,counted_output]
  exact ⟨rfl,rfl,rfl,charged _ _ _⟩

/-- The allowance concerns layers kept *between* calls. -/
inductive Storage where
  | rebuild
  | keep
  deriving DecidableEq, Repr

open Storage

@[noinline] def batch (layers : Layers) (ys : List Input) :=
  ys.map (applyLayers layers)

@[noinline] def one (order : Order) (y : Input) :=
  decode p columns (disagreement y) order

def dispatch (order : Order) (ys : List Input) : Storage → List (Vector Bit 17)
  | rebuild => ys.map (one order)
  | keep => batch (install order) ys

def fits (slots : Nat) (s : Storage) := s = rebuild ∨ 17 ≤ slots

instance (slots : Nat) (s : Storage) : Decidable (fits slots s) := by
  unfold fits
  infer_instance

def visits : Order → Nat
  | [] => 0
  | _::xs => xs.length + visits xs

theorem visits_eq (order : Order) :
    visits order = (List.range order.length).sum := by
  induction order with
  | nil => rfl
  | cons x xs ih =>
    rw [visits,ih,List.length_cons,List.range_succ,List.sum_append,Nat.add_comm]
    rfl

theorem dimensions (e : Fin 17 ≃ Fin 17) :
    (install (List.ofFn e)).length = 17 ∧ visits (List.ofFn e) = 136 := by
  have length (xs : Order) : (install xs).length = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => exact congrArg Nat.succ ih
  rw [length,visits_eq,List.length_ofFn]
  decide

/-- Charge a visit per suffix column during preparation and a one-time
retention fee per saved layer. Execution and reporting are common. -/
def setup (requests fee : Nat) : Storage → Nat
  | rebuild => visits fixed * requests
  | keep => visits fixed + fixed.length * fee

def storage (slots requests fee : Nat) :=
  Optimization.Choice.select [rebuild,keep] (fits slots) (setup requests fee)

theorem storage_result (e : Fin 17 ≃ Fin 17) (ys : List Input)
    (slots fee : Nat) (s : Storage) (h : storage slots ys.length fee = some s) :
    fits slots s ∧
    dispatch (List.ofFn e) ys s =
      ys.map fun y => decode p columns (disagreement y) (List.ofFn e) := by
  refine ⟨(Optimization.Choice.selected h).1.2,?_⟩
  cases s with
  | rebuild => rfl
  | keep => exact retained _ _

example : storage 17 1 0 = some rebuild ∧ storage 17 16 0 = some keep ∧
    storage 16 16 0 = some rebuild ∧ storage 17 16 120 = some rebuild := by decide

end PacketTransfer
