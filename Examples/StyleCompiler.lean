import Examples.StyleEditor
import Applications.Incremental.Pass

/-! Compile a sequence of scoped stamps. Each emits one mark and returns
the incoming style unchanged. A theme branches on that style. -/
namespace StyleRepair

structure Program where
  lines : List Line
  scope : List (Char × Bool) := []
  theme : Bool × Bool := (false, true)
  service : Bool := false
  deriving DecidableEq, Repr

/-- Source meaning. The whole program fails if any named stamp is unbound. -/
def mark (p : Program) (style : Bool) : Op → Option Bool
  | .stamp => some style
  | .blue => some true
  | .named => p.scope.lookup 'x'
  | .theme => some (if style then p.theme.2 else p.theme.1)
  | .call => some p.service

def direct (p : Program) (style : Bool) := (view p.lines).mapM (mark p style)

/-- Dependency discovery projects the environment without searching it. -/
inductive Query where
  | stamp | blue | lookup (scope : List (Char × Bool))
  | theme (table : Bool × Bool) | call
  deriving DecidableEq, Repr

def query (p : Program) : Op → Query
  | .stamp => .stamp
  | .blue => .blue
  | .named => .lookup p.scope
  | .theme => .theme p.theme
  | .call => .call

inductive Resolved where
  | current | fixed (color : Bool) | branch (plain blue : Bool) | external
  deriving DecidableEq, Repr

def resolve : Query → Option Resolved
  | .stamp => some .current
  | .blue => some (.fixed true)
  | .lookup env => (env.lookup 'x').map .fixed
  | .theme t => some (.branch t.1 t.2)
  | .call => some .external

/-- A target block returns one mark. Branches select between literal
instructions. Uniform branches are folded during lowering. -/
inductive Code where
  | readStyle | literal (color : Bool) | test (yes no : Code) | invoke
  deriving DecidableEq, Repr

def lower : Resolved → Code
  | .current => .readStyle
  | .fixed b => .literal b
  | .branch a b => if a = b then .literal a else .test (.literal b) (.literal a)
  | .external => .invoke

def run (service style : Bool) : Code → Bool
  | .readStyle => style
  | .literal b => b
  | .test yes no => if style then run service style yes else run service style no
  | .invoke => service

def emit := Option.map lower

def discover (p : Program) := (view p.lines).map (query p)
def compile (p : Program) := ((discover p).map resolve).map emit

def execute (service style : Bool) (blocks : List (Option Code)) :=
  blocks.mapM (Option.map (run service style))

theorem block_correct (p : Program) (style : Bool) (op : Op) :
    (emit (resolve (query p op))).map (run p.service style) = mark p style op := by
  cases op with
  | named => simp [emit, query, resolve, mark, Option.map_map, Function.comp_def, lower, run]
  | theme =>
    simp only [emit, query, resolve, mark, Option.map_some, lower]
    split <;> simp_all [run, apply_ite]
  | _ => rfl

theorem execute_compile (p : Program) (style : Bool) :
    execute p.service style (compile p) = direct p style := by
  unfold execute compile discover direct
  induction view p.lines with
  | nil => rfl
  | cons op ops ih => simp only [List.map_cons, List.mapM_cons, block_correct, ih]

inductive Problem where
  | oldSpelling | unbound
  deriving DecidableEq, Repr

/-- Ordered diagnostics use zero-based offsets in the LF-terminated UTF-8
rendering. A failed block marks an unresolved name. -/
def diagnostics : Nat → List Line → List (Option Code) → List (Nat × Problem)
  | n, l :: ls, b :: bs =>
    let rest := diagnostics (n + l.text.utf8ByteSize + 1) ls bs
    if b.isNone then (n, .unbound) :: rest
    else if l.token = .upper then (n, .oldSpelling) :: rest else rest
  | _, _, _ => []

def report (p : Program) (blocks : List (Option Code)) :=
  (blocks, diagnostics 0 p.lines blocks)

open Incremental Incremental.Stateful Incremental.Pass

abbrev compiler (evict : Bool) := Stateful.comp (rows emit evict) (rows resolve evict)

def edits (initial : Program) (ps : List Program) :=
  ps.foldl (fun _ p => p) initial

def repair (evict : Bool) (initial : Program) (ps : List Program) :=
  let c := compiler evict
  c.replay (c.init (discover initial)) (ps.map discover)

def result (evict : Bool) (initial : Program) (ps : List Program) : List (Option Code) :=
  (compiler evict).observe (repair evict initial ps)

theorem result_eq (evict : Bool) (p : Program) (ps : List Program) :
    result evict p ps = compile (edits p ps) := by
  have laws := (rows_laws resolve evict).comp (rows_laws emit evict)
  have h : (ps.map discover).foldl (replacement (List Query)).update (discover p) =
      discover (edits p ps) := by
    induction ps generalizing p with
    | nil => rfl
    | cons q qs ih => exact ih q
  exact (laws.replay _ _ (laws.init (discover p)) (ps.map discover)).trans
    (congrArg (List.map emit ∘ List.map resolve) h)

theorem report_eq (evict : Bool) (p : Program) (ps : List Program) :
    report (edits p ps) (result evict p ps) =
      report (edits p ps) (compile (edits p ps)) := by rw [result_eq]

theorem repaired_execution (evict : Bool) (p : Program) (ps : List Program) (style : Bool) :
    execute (edits p ps).service style (result evict p ps) = direct (edits p ps) style := by
  rw [result_eq, execute_compile]

end StyleRepair
