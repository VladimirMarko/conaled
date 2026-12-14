import Bound

namespace HistoryCost
open Branches

/-- Counts for one execution. The scan column combines left append cells
and prefix visits. Pairs count only outputs constructed by sequencing. -/
structure Work where
  calls : Nat := 0
  invokes : Nat := 0
  scans : Nat := 0
  pairs : Nat := 0
  copied : Nat := 0
  deriving Repr, DecidableEq

def Work.plus (a b : Work) : Work :=
  ⟨a.calls+b.calls, a.invokes+b.invokes, a.scans+b.scans, a.pairs+b.pairs, a.copied+b.copied⟩

def single : Work := {calls := 1}
def append (xs : Runs) : Work := {calls := 1, scans := xs.length}

/-- Charge prefix visits, output pairs and left-hand event cells copied by (++). -/
def combine (xs : Runs) (k : Bool → Runs) : Work :=
  xs.foldl (fun acc e =>
    let n := (k e.2).length
    acc.plus {scans := 1, pairs := n, copied := n * e.1.length}) single

def switch (xs l r : Runs) : Work :=
  combine xs (fun b => if b then r else l)

section
open HistoryCompiler FirstOrderCompiler StackMachine

def charge : {a b : Ty} → Op a b → Val Runs a → Work
  | _, _, .alt, x => append x.1
  | _, _, .pick, x => switch x.1 x.2.1 x.2.2
  | _, _, _, _ => single

def bill : Instr Op a s b t → Val Runs a → Work
  | .primitive op, x => charge op x
  | _, _ => {}

def trace (event : Bool → List Bool) : Program Op a s b t → Val Runs a × Stack Runs s →
    (Val Runs b × Stack Runs t) × Work
  | .nil, x => (x, {})
  | .cons i p, x =>
    let r := trace event p (runInstr (operations event) i x)
    (r.1, (bill i x.1).plus r.2)

theorem combine_calls (xs : Runs) (k : Bool → Runs) : (combine xs k).calls = 1 := by
  have aux (w : Work) : (xs.foldl (fun acc e =>
      let n := (k e.2).length
      acc.plus {scans := 1, pairs := n, copied := n * e.1.length}) w).calls = w.calls := by
    induction xs generalizing w with
    | nil => rfl
    | cons a l ih => rw [List.foldl_cons, ih]; rfl
  exact aux _

theorem bill_calls (i : Instr Op a s b t) (x : Val Runs a) :
    (bill i x).calls = Traversal.charge i := by
  cases i with
  | primitive op =>
    cases op with
    | pick => exact combine_calls _ _
    | _ => rfl
  | _ => rfl

theorem trace_eq (event : Bool → List Bool) (p : Program Op a s b t)
    (x : Val Runs a × Stack Runs s) :
    (trace event p x).1 = StackMachine.run (operations event) p x ∧
    (trace event p x).2.calls = Traversal.calls p := by
  induction p with
  | nil => exact ⟨rfl, rfl⟩
  | cons i p ih =>
    simp only [trace, StackMachine.run, Work.plus, Traversal.calls, bill_calls, (ih _).1, (ih _).2]
    exact ⟨trivial, trivial⟩

def metered (c : HistoryCompiler.Code Γ) (ρ : Val Runs (context Γ)) :=
  trace full ((compile (target Op (operations full)) c).code []) (ρ, ())

end
end HistoryCost
