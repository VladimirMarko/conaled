import Applications.Incremental.Linked
import Examples.StyleCompiler

/-! Snapshot links for a two-region style file. A header binds or clears x
for its region. Comments belong to individual records. -/
namespace StyleRepair.Linked

open Incremental.Linked

abbrev Binding := Option Bool
abbrev Document := Session Binding Line
abbrev Patch := Incremental.Linked.Request Binding Line (List Char)

def program (e : Binding) (ls : List Line) : Program :=
  { lines := ls, scope := e.toList.map fun b => ('x', b) }

def comment (cs : List Char) (l : Line) : Line := { l with comment := cs }

structure Entry where
  line : Line
  block : Option Code
  deriving Repr, DecidableEq

def build (e : Binding) (l : Line) : Entry :=
  ⟨l, emit (resolve (query (program e []) l.token.op))⟩

def cache : Adapter Binding Line (List Char) Entry where
  prepare := build
  source := Entry.line
  amend cs row := { row with line := comment cs row.line }

theorem cache_laws : Laws cache comment := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Offsets are deferred until a caller requests a complete report. -/
def header : Binding → String
  | none => "-"
  | some false => "0"
  | some true => "1"

structure Output where
  revision : Nat
  reply : Reply
  records : List String
  blocks : List (Option Code)
  issues : List (Nat × Problem)
  deriving Repr, DecidableEq

def render (s : Document) (a b : List (Option Code)) : Output :=
  let xs := s.page.left.items
  let ys := s.page.right.items
  let front := header s.page.left.context :: xs.map Line.text
  let back := header s.page.right.context :: ys.map Line.text
  let start := front.foldl (fun n x => n + x.utf8ByteSize + 1) 0
  ⟨s.revision, s.reply, front ++ back, a ++ b,
    diagnostics 2 xs a ++ diagnostics (start + 2) ys b⟩

def rebuild (s : Document) : Output :=
  let a := s.page.left
  let b := s.page.right
  render s (compile (program a.context a.items)) (compile (program b.context b.items))

def observe (s : Session Binding Entry) : Output :=
  let doc := s.page.map (fun _ => Entry.line)
  render ⟨s.revision, doc, s.reply⟩ (s.page.left.items.map Entry.block)
    (s.page.right.items.map Entry.block)

theorem observe_store (s : Document) : observe (store cache s) = rebuild s := by
  have recover (t : Region Binding Line) :
      (t.map cache.prepare).map (fun _ => Entry.line) = t := by
    simp [Region.map, cache, List.map_map, Function.comp_def, build]
  have blocks (t : Region Binding Line) :
      (t.map cache.prepare).items.map Entry.block = compile (program t.context t.items) := by
    simp [Region.map, cache, List.map_map, Function.comp_def, build, compile, discover, view]
    rfl
  simp only [observe, store, Page.map, recover, blocks, rebuild]

def edit (s : Document) (qs : List Patch) := qs.foldl (step (plain comment)) s
def repair (s : Document) (qs : List Patch) := qs.foldl (step cache) (store cache s)

/-- Apply to any prefix to recover that reply, including failed requests. -/
theorem correct (s : Document) (qs : List Patch) :
    observe (repair s qs) = rebuild (edit s qs) :=
  (congrArg observe (cache_laws.history s qs)).trans (observe_store _)

end StyleRepair.Linked
