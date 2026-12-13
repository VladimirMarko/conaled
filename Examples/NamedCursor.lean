import Applications.Sequences.CursorRotation
import Examples.SemanticTypeExtension
import Examples.NamedChoices

/-! Run a named program at two physical layouts of the same selected queue. -/
namespace Examples.NamedCursor
open CategoricalCompiler Sequences.AbstractFIFO Sequences.AbstractFIFO.CursorExtension
open Sequences.Symmetric SemanticTypeExtension
open SquareKit.NamedChoices (natural checkName parts)

inductive Layout where
  | front | back

def encode : Layout → List Nat → SymList Nat
  | .front, xs => toSL xs
  | .back, xs => reverseSL (toSL xs.reverse)

theorem represents (l : Layout) (xs : List Nat) :
    (representation Nat).Rel (encode l xs) xs := by
  cases l with
  | front => exact ⟨inv_toSL _, fromSL_toSL _⟩
  | back =>
    exact ⟨inv_reverseSL _ (inv_toSL _), by
      rw [encode, fromSL_reverseSL, fromSL_toSL, List.reverse_reverse]⟩

def load (l : Layout) (d : Semantic) : Runtime :=
  ⟨encode l d.value, Fin.cast (congrArg (fun n => n+1)
    (admissible _ _ (represents l d.value)).symm) d.position⟩

theorem load_related (l : Layout) (d : Semantic) :
    Related (representation Nat).Rel (load l d) d :=
  ⟨represents l d.value, rfl⟩

def compiled (t : Program Nat) (l : Layout) (d : Semantic) : Runtime :=
  execute _ (symmetric_correct Nat) admissible t (load l d)

abbrev View := List Nat × Nat

def observe (c : Runtime) : View := (fromSL c.value, c.position.val)

def view (d : Semantic) : View := (d.value, d.position.val)

theorem agrees (t : Program Nat) (l : Layout) (d : Semantic) :
    observe (compiled t l d) = view (reference t d) :=
  let h := execute_related _ (symmetric_correct Nat) admissible t (load_related l d)
  Prod.ext h.1.2 h.2

abbrev Names (Γ : Ctx) := List (String × Var Γ .base)
abbrev Body (Γ : Ctx) := Term (Extension.Prim Nat) Γ .base

def lookup (env : Names Γ) (name : String) : Except String (Body Γ) := do
  let some v := env.lookup name | throw s!"unknown queue {name}"
  return .var v

def operation (op : String) : Except String (Extension.Prim Nat .base .base) :=
  match parts op with
  | ["rotate"] => .ok (.inr .rotate)
  | ["drop"] => .ok (.inl (.command .delete))
  | ["push", x] => match natural x with
    | some k => .ok (.inl (.command (.enqueue k)))
    | none => .error "expected natural after push:"
  | _ => .error "expected rotate, drop or push:N"

def parseBody {Γ : Ctx} (env : Names Γ) (pos : Nat) : List String → Except String (Body Γ)
  | ["return", name] => lookup env name
  | "let" :: name :: op :: arg :: rest => do
    checkName (pos+1) name
    let action ← operation op
    let t ← lookup env arg
    let next : Names (.base :: Γ) := (name, .here) :: env.map fun (n, v) => (n, .there v)
    return .letE (.prim action t) (← parseBody next (pos+4) rest)
  | _ => .error s!"token {pos}: expected let or return"

def parse : List String → Except String (Semantic × Program Nat)
  | "input" :: name :: queue :: "at" :: index :: rest => do
    checkName 2 name
    let some xs := if queue == "[]" then some [] else
        (queue.toList.splitOn ',').mapM (fun cs => natural (String.ofList cs))
      | throw "expected comma-separated naturals"
    let some i := natural index | throw "expected natural position"
    if h : i < xs.length + 1 then
      return (⟨xs, ⟨i,h⟩⟩, ← parseBody [(name, .here)] 6 rest)
    else throw s!"position {i} past end {xs.length}"
  | _ => .error "expected input NAME QUEUE at POSITION"

def both (src : List String) : Except String (View × View) :=
  (parse src).map fun (d, t) => (observe (compiled t .front d), observe (compiled t .back d))

theorem replay (src : List String) :
    both src = (parse src).map fun (d, t) =>
      (view (reference t d), view (reference t d)) := by
  unfold both
  simp only [agrees]

end Examples.NamedCursor
