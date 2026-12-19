import Applications.Stack.GrammarTable
import Examples.PacketQuotient

namespace PacketReplay
open GrammarTable FiniteGrammar PacketParser PacketParser.Quotient SquareKit.FiniteService

abbrev Answer := Option Mark

def executeImage (x : Image Answer) :=
  compiled (CommandDriver.build (emit x.rows)) (read x none)

def installed : Image Answer :=
  ⟨0,[⟨0,3,1⟩,⟨1,2,3⟩,⟨2,3,3⟩,⟨3,3,3⟩],[none,none,some (false,true),none]⟩

inductive Mode where
  | branch
  | exact
  deriving Repr, DecidableEq

/-- A branch answer uses a canonical zero annotation. -/
def Mode.observe : Mode → Answer → Answer
  | .exact, a => a
  | .branch, a => a.map fun m => (m.1,false)

def Mode.view (m : Mode) (l : List Mark) := m.observe l.head?

def Checks (g : Grammar Mark) (want via : Mode) (x : Image Answer) :=
  Valid g via.view x ∧ ∀ r ∈ pool g,
    want.observe (via.view (answers r [])) = want.view (answers r [])

instance (g : Grammar Mark) (want via : Mode) (x : Image Answer) :
    Decidable (Checks g want via x) := by unfold Checks; infer_instance

def service (want : Mode) (x : Image Answer) :=
  compiled (CommandDriver.build (emit x.rows)) (want.observe ∘ read x none)

theorem square {g : Grammar Mark} {want via : Mode} {x : Image Answer}
    (h : Checks g want via x) :
    Square (oracle (want.view ∘ answers g)) (service want x) (Prod.map (code g via.view) id) := by
  apply PacketParser.compile
  · exact step g via.view h.1
  · intro w
    have e := h.2 _ (member g w)
    simpa only [Function.comp_apply,readout g via.view h.1,residual_answers,List.append_nil] using e

theorem replay {g : Grammar Mark} {want via : Mode} {x : Image Answer}
    (h : Checks g want via x) (is : List LanguageWitnesses.ParserSession.Request) :
    run (service want x) (x.start,false) is =
      Prod.map id (Prod.map (code g via.view) id)
        (run (oracle (want.view ∘ answers g)) ([],false) is) := by
  rw [h.1.1]
  exact cuts (square h) ([],false) is

theorem direct_checked (g : Grammar Mark) (want : Mode) :
    Checks g want want (direct g want.view) := by
  refine ⟨valid g want.view,fun r _ => ?_⟩
  cases want <;> simp [Mode.view,Mode.observe,Option.map_map,Function.comp_def]

theorem literal : Checks (packet true) .exact .exact installed := by decide

example : ¬ Checks (packet true) .exact .exact
    {installed with outputs := [none,none,some (false,false),none]} := by decide

/-- The policy instantiates the imported grammar theorem. Retain its
source index even when the external view erases every annotation. -/
def Linked (policy dependency : Bool) (want : Mode) (x : Image Answer) :=
  dependency = policy ∧ Checks (packet dependency) want want x

instance (t d : Bool) (m : Mode) (x : Image Answer) :
    Decidable (Linked t d m x) := by unfold Linked; infer_instance

theorem linked_run {t d : Bool} {m : Mode} {x : Image Answer} (h : Linked t d m x)
    (is : List LanguageWitnesses.ParserSession.Request) :
    run (service m x) (x.start,false) is =
      Prod.map id (Prod.map (code (packet t) m.view) id)
        (run (oracle (m.view ∘ successes t)) ([],false) is) := by
  have e := replay h.2 is
  rw [funext (matches_packet d),h.1] at e
  exact e

theorem installed_run (is : List LanguageWitnesses.ParserSession.Request) :
    run (executeImage installed) (installed.start,false) is =
      Prod.map id (Prod.map CommandChange.phase id)
        (run (oracle (chosen true)) ([],false) is) := by
  have h : Linked true true .exact installed := ⟨rfl,literal⟩
  have e := linked_run h is
  change run (executeImage installed) _ _ =
    Prod.map id (Prod.map (code (packet true) List.head?) id) _ at e
  rw [funext (phase_calculated true)] at e
  exact e

example : (run (executeImage installed) (0,false) interruption).2 = (2,true) := by decide

def branchImage := direct (packet true) Mode.branch.view

example : Linked true true .branch branchImage ∧
    Checks (packet false) .branch .branch branchImage ∧
    ¬ Linked true false .branch branchImage := by decide

def badStep := {installed with rows := ⟨1,3,3⟩ :: installed.rows}

example : ¬ Checks (packet true) .exact .exact badStep := by decide

def smallFork := direct fork Mode.branch.view
def richFork := direct fork Mode.exact.view

example : Checks fork .branch .branch smallFork ∧ Checks fork .branch .exact richFork ∧
    ¬ Checks fork .exact .branch smallFork ∧ Checks fork .exact .exact richFork := by decide

end PacketReplay
