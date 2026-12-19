import Examples.PacketReplay

/-! Optional proposal generation. Replay needs only PacketReplay. -/
namespace PacketDiscovery
open PacketReplay PacketParser PacketParser.Quotient FiniteGrammar GrammarTable

inductive Problem where
  | seed (expected got : Nat)
  | transition (state : Nat) (bit : Bool) (expected got : Nat)
  | output (state : Nat) (expected : Answer) (got : Option Answer)
  | observer (word : List Bool) (expected got : Answer)
  | unchecked
  deriving Repr, DecidableEq

/-- Diagnostic examples are hints. Only the independent checker admits
an image. An observer disagreement must occur on a production word since
both modes return none on every other input. -/
def explain (g : Grammar Mark) (want via : Mode) (x : Image Answer) : Problem := Id.run do
  let start := code g via.view []
  if start != x.start then return .seed start x.start
  for n in List.range (classes g via.view).length do
    for b in [false,true] do
      let expected := delta g via.view n b
      let got := lookup x.rows n b
      if expected != got then return .transition n b expected got
    let expected := out g via.view n
    if some expected != x.outputs[n]? then return .output n expected x.outputs[n]?
  for (w,_) in g do
    let expected := want.view (answers g w)
    let got := want.observe (via.view (answers g w))
    if expected != got then return .observer w expected got
  return .unchecked

structure Result where
  rejected : List (Mode × Problem)
  selected : Option (Mode × Image Answer)
  deriving Repr, DecidableEq

def search (g : Grammar Mark) (want : Mode) : List Mode → Result
  | [] => ⟨[],none⟩
  | via :: rest =>
    let x := direct g via.view
    if Checks g want via x then ⟨[],some (via,x)⟩
    else
      let next := search g want rest
      ⟨(via,explain g want via x) :: next.rejected,next.selected⟩

def discover (g : Grammar Mark) (want : Mode) (budget : Nat) :=
  search g want ([Mode.branch,.exact].take budget)

theorem sound (g : Grammar Mark) (want : Mode) (modes : List Mode) (m : Mode)
    (x : Image Answer) (h : (search g want modes).selected = some (m,x)) :
    Checks g want m x := by
  induction modes with
  | nil => contradiction
  | cons via rest ih =>
    by_cases e : Checks g want via (direct g via.view)
    · simp [search,e] at h
      obtain ⟨rfl,rfl⟩ := h
      exact e
    · exact ih (by simpa [search,e] using h)

example : discover fork .exact 1 =
    ⟨[(.branch,.observer [true] (some (false,true)) (some (false,false)))],none⟩ := by decide

example : (discover fork .exact 2).selected = some (.exact,richFork) ∧
    (discover fork .branch 1).selected = some (.branch,smallFork) := by decide

example : explain (packet true) .exact .exact badStep = .transition 1 false 2 3 := by decide

inductive Verdict where
  | unknown (attempts : List (Mode × Problem))
  | found (via : Mode) (image : Image Answer) (earlier : List (Mode × Problem))
  deriving Repr, DecidableEq

def query (g : Grammar Mark) (want : Mode) (budget : Nat) : Verdict :=
  let result := discover g want budget
  match result.selected with
  | some (m,x) => .found m x result.rejected
  | none => .unknown result.rejected

theorem query_run {g : Grammar Mark} {want via : Mode} {budget : Nat}
    {x : Image Answer} {rejected : List (Mode × Problem)}
    (h : query g want budget = .found via x rejected)
    (is : List LanguageWitnesses.ParserSession.Request) :
    SquareKit.FiniteService.run (service want x) (x.start,false) is =
      Prod.map id (Prod.map (code g via.view) id)
        (SquareKit.FiniteService.run (oracle (want.view ∘ answers g)) ([],false) is) := by
  dsimp only [query] at h
  split at h
  · rename_i m y e
    cases h
    exact replay (sound g want ([Mode.branch,.exact].take budget) via x e) is
  · contradiction

example : query (packet true) .exact 2 =
    .found .exact installed [(.branch,.observer [true,false] (some (false,true))
      (some (false,false)))] := by decide

end PacketDiscovery

namespace PacketDiscovery
open PacketReplay PacketParser PacketParser.Quotient GrammarTable

/-- The weaker representation suffices for this exact caller because
all selected annotations already equal the canonical branch annotation. -/
example : let g := [([true],(true,false)),([true,false],(false,false))]
    query g .exact 1 = .found .branch (direct g Mode.branch.view) [] := by decide

end PacketDiscovery
