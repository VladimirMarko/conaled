import Examples.StyleCompiler

/-! Same program for text, view, resolution, execution and measured repair. -/
namespace StyleRepair

open Incremental Incremental.Pass

def start : Program := { lines := source }
def changed : Program := { lines := moved }
def trial : Program := { lines := [moved[1], moved[0]] }

-- The existing scoped blue stamp followed by an ordinary stamp.
example : execute false false (result false start [changed, trial]) = some [true, false] :=
  (repaired_execution false start [changed, trial] false).trans rfl

def actions (evict : Bool) (p q : Program) :=
  let s := repair evict p [q]
  (s.1.map Row.action, s.2.map Row.action)

example : actions false start changed = ([.reuse, .miss], [.reuse, .miss]) := by decide
example : actions true start changed = ([.cold, .cold], [.cold, .cold]) := by decide

def expanded : Program where
  lines := [⟨.stamp, []⟩, ⟨.upper, []⟩, ⟨.named, []⟩, ⟨.theme, []⟩, ⟨.call, []⟩]
  scope := [('x', true)]

def shifted : Program := { expanded with
  lines := ⟨.stamp, " # hi".toList⟩ :: expanded.lines.tail }
def shadow : Program := { expanded with scope := ('x', false) :: expanded.scope }
def unbound : Program := { expanded with scope := [] }
def relink : Program := { expanded with service := true }
def imported : Program := { expanded with theme := (false, false) }
def shorter : Program := { expanded with lines := expanded.lines.take 3 }

def hits : List Action := List.replicate 5 .reuse

example : actions false expanded shifted = (hits, hits) ∧
    compile expanded = compile shifted ∧
    (report expanded (compile expanded)).2 = [(2, .oldSpelling)] ∧
    (report shifted (result false expanded [shifted])).2 = [(7, .oldSpelling)] := by decide

example : actions false expanded shadow =
    ([.reuse, .reuse, .miss, .reuse, .reuse], [.reuse, .reuse, .miss, .reuse, .reuse]) ∧
    (result false expanded [shadow])[2]? = some (some (.literal false)) := by decide

example : (report unbound (result false expanded [unbound])).2 =
    [(2, .oldSpelling), (4, .unbound)] ∧
    execute false false (result false expanded [unbound]) = none := by decide

example : execute false false (result false expanded [unbound, shadow]) =
    some [false, false, false, false, false] :=
  (repaired_execution false expanded [unbound, shadow] false).trans rfl

example : actions false expanded relink = (hits, hits) ∧
    compile expanded = compile relink ∧
    direct expanded false ≠ direct relink false := by decide

example : direct expanded false = direct imported false ∧
    direct expanded true ≠ direct imported true ∧
    actions false expanded imported =
      ([.reuse, .reuse, .reuse, .miss, .reuse], [.reuse, .reuse, .reuse, .miss, .reuse]) ∧
    result false expanded [imported] ≠ compile expanded := by decide

example : actions false expanded shorter = ([.reuse, .reuse, .reuse], [.reuse, .reuse, .reuse]) ∧
    actions false shorter expanded =
      ([.reuse, .reuse, .reuse, .cold, .cold], [.reuse, .reuse, .reuse, .cold, .cold]) := by decide

-- Resolving an unchanged use against a larger scope, then reusing the lowered block.
example : actions false expanded { expanded with scope := ('z', false) :: expanded.scope } =
    ([.reuse, .reuse, .miss, .reuse, .reuse], hits) := by decide

-- Elaboration loses the choice between a name and a literal. A later
-- shadowing edit separates them. There is no permission to pick for the author.
def literal : Program := { expanded with lines := [⟨.blue, []⟩] }
def named : Program := { expanded with lines := [⟨.named, []⟩] }

def rebind (p : Program) (env : List (Char × Bool)) := { p with scope := env }

theorem ambiguous : compile named = compile literal ∧
    Future.answers rebind compile named [shadow.scope] ≠
      Future.answers rebind compile literal [shadow.scope] := by decide

abbrev rebindings : ChangeObj := ⟨Program, List (Char × Bool), rebind⟩

theorem cannot_share {r : Stateful.Ops rebindings (replacement (List (Option Code)))}
    {V : Program → r.State → Prop} (h : Stateful.Laws compile r V)
    {s : r.State} (hn : V named s) (hl : V literal s) : False :=
  ambiguous.2 (congrFun (Future.shared_state h hn hl) [shadow.scope])

/-- Counts in units of rows and whole-key comparisons. A miss or cold
fallback runs the stage function once. Counting itself is outside the tariff. -/
structure Work where
  retained : Nat
  comparisons : Nat
  misses : Nat
  cold : Nat
  deriving DecidableEq, Repr

def count (a : List Action) : Work :=
  ⟨a.length, a.count .reuse + a.count .miss, a.count .miss, a.count .cold⟩

def profile (evict : Bool) (p q : Program) :=
  let a := actions evict p q
  (count a.1, count a.2)

example : profile false expanded shifted = (⟨5,5,0,0⟩, ⟨5,5,0,0⟩) ∧
    profile true expanded shifted = (⟨5,0,0,5⟩, ⟨5,0,0,5⟩) := by decide

example : profile false expanded imported = (⟨5,5,1,0⟩, ⟨5,5,1,0⟩) ∧
    profile false shorter expanded = (⟨5,3,0,2⟩, ⟨5,3,0,2⟩) := by decide

end StyleRepair
