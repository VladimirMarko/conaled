import Applications.Languages.FiniteReadout
import Examples.PacketReplay

/-! Change a branch client's output table to support an exact caller. -/
namespace PacketReadout
open PacketReplay PacketParser PacketParser.Quotient FiniteGrammar FiniteReadout
open GrammarTable (Image Valid step)
open SquareKit.FiniteService

def branchKey (r : Grammar Mark) := Mode.branch.view (answers r [])
abbrev Wanted (r : Grammar Mark) (a : Answer) := a = Mode.exact.view (answers r [])
def proposed (g : Grammar Mark) :=
  derive (pool g) branchKey Wanted ((pool g).map fun r => (answers r []).head?).dedup none

theorem possible (g : Grammar Mark) :
    Fits (pool g) branchKey Wanted (FiniteReadout.read (proposed g) none) ↔
      ∃ f, Fits (pool g) branchKey Wanted f := by
  refine ⟨fun h => ⟨_,h⟩, ?_⟩
  rintro ⟨f,h⟩
  apply complete _ _ _ _ _ h
  intro r hr
  exact List.mem_dedup.mpr (List.mem_map.mpr ⟨r,hr,(h r hr).symm⟩)

def install (x : Image Answer) (data : List (Answer × Answer)) : Image Answer :=
  { x with outputs := x.outputs.map (FiniteReadout.read data none) }

theorem replay {g : Grammar Mark} {x : Image Answer} {data : List (Answer × Answer)}
    (stepOk : Valid g Mode.branch.view x)
    (ok : Fits (pool g) branchKey Wanted (FiniteReadout.read data none))
    (is : List LanguageWitnesses.ParserSession.Request) :
    run (executeImage (install x data)) (x.start,false) is =
      Prod.map id (Prod.map (code g Mode.branch.view) id)
        (run (oracle (Mode.exact.view ∘ answers g)) ([],false) is) := by
  rw [stepOk.1]
  refine cuts (q := executeImage (install x data))
    (f := Prod.map (code g Mode.branch.view) id) ?_ ([],false) is
  unfold executeImage
  apply PacketParser.compile
  · exact step (x := x) _ _ stepOk
  · intro w
    have h := ok _ (member g w)
    simp only [Function.comp_apply, install, GrammarTable.read, List.getElem?_map,
      (stepOk.2 _ (cover g Mode.branch.view w)).1, Option.map_some, Option.getD_some, observe]
    simpa only [Wanted, branchKey, residual_answers,List.append_nil] using h

def imported : List (Answer × Answer) := [(some (false,false), some (false,true)), (none,none)]

example : proposed (packet true) = imported ∧
    Fits (pool (packet true)) branchKey Wanted (read imported none) ∧
    ¬ Fits (pool (packet false)) branchKey Wanted (read imported none) := by decide

example : install branchImage imported = installed ∧
    ¬ Checks (packet true) .exact .branch branchImage ∧
    ¬ Fits (pool fork) branchKey Wanted (read (proposed fork) none) := by decide

theorem conflict (f : Answer → Answer) : ¬ Fits (pool fork) branchKey Wanted f := by
  refine obstruction _ _ _ (member fork [false]) (member fork [true]) rfl ?_ f
  intro y h h'
  exact (by decide : some (false,false) ≠ some (false,true)) (h.symm.trans h')

theorem checked_run (is : List LanguageWitnesses.ParserSession.Request) :
    run (executeImage (install branchImage imported)) (branchImage.start,false) is =
      Prod.map id (Prod.map (code (packet true) Mode.branch.view) id)
        (run (oracle (chosen true)) ([],false) is) := by
  have e := replay (g := packet true) (x := branchImage) (data := imported)
    (GrammarTable.valid _ _) (by decide) is
  rw [funext (matches_packet true)] at e
  exact e

example : Fits (pool (packet true)) branchKey Wanted (read imported.reverse none) ∧
    ¬ Fits (pool (packet true)) branchKey Wanted (read [(none,none)] none) := by decide

example : install branchImage (proposed (packet false)) = branchImage := by decide

end PacketReadout
