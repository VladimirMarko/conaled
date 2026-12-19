import Provider

namespace Trial
open PacketParser PacketParser.Quotient PacketReplay GrammarTable
open LanguageWitnesses.ParserSession SquareKit.FiniteService

def want := Mode.branch
attribute [local instance] first
def selected := Choice.prefer
def image : Image Answer :=
  ⟨0,[⟨0,3,1⟩,⟨1,2,3⟩,⟨2,3,3⟩,⟨3,3,3⟩],[none,none,some (false,false),none]⟩

def migrate (old : Raw) : Saved := ⟨old⟩
def invoke (s : Saved) (is : List Request) :=
  Prod.map id save (run (service want image) (restore s) is)

theorem resolution : preference = some selected := by decide
theorem linked : Linked selected selected want image := by decide
theorem migration (old : Raw) : restore (migrate old) = old := rfl

def encodeState := Prod.map CommandChange.phase (id : Bool → Bool)

theorem states (p : Bool) (m : Mode) (w : Word) :
    FiniteGrammar.code (packet p) m.view w = CommandChange.phase w := by
  rcases w with _|⟨_|_,_|⟨_|_,_|⟨a,as⟩⟩⟩ <;> cases p <;> cases m <;> rfl

theorem future (s : Source) (is : List Request) :
    invoke (migrate (encodeState s)) is =
      Prod.map id (save ∘ encodeState)
        (run (oracle (want.view ∘ successes selected)) s is) := by
  have h := cuts (square linked.2) s is
  rw [funext (states selected want),funext (matches_packet selected)] at h
  unfold invoke
  rw [migration]
  change Prod.map id save (run _ (Prod.map CommandChange.phase id s) _) = _
  rw [h]
  rfl

end Trial
