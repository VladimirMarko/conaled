import Ordinary
import Replace
import Boundary

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Ordinary
open FirstOrderCompiler StackMachine Progress.Sequence CounterZip

def decodeCursor (v : Val Nat full) : Val Nat pos :=
  ((PairCheck.total v.1.1,PairCheck.total v.1.2), v.2)

def asSource (p q : Nat) : Source State :=
  ⟨_, (run denote startCode ((),())).1, transition ((programBody p q).emit [])⟩

theorem both (p q : Nat) :
    decode (asSource p q) = decode (output p q) := by
  unfold decode asSource output
  refine (congrArg (meaning (transition ((programBody p q).emit []))) Ordinary.started).trans ?_
  exact ((sim p q).meaning_eq start).trans (((infinite p q).meaning_eq (project start)).trans
    ((projected p q).meaning_eq start)).symm |>.trans (congrArg (meaning _) (init_eq p q none).symm)

theorem swap_code {A : Type} (p q : Nat) (t : Pipeline Inlet A) :
    interpret (attach (asSource p q)) t = interpret (attach (output p q)) t := by
  apply replacement
  rintro _ ⟨⟩
  exact both p q

theorem replay_both (p q : Nat) (s : Place) (ns : List Nat) :
    ns.foldl (Pulls.resume (sticky (generate p q none).step)) ([],some (pack (project s))) =
      Prod.map id (Option.map decodeCursor)
        (ns.foldl (Pulls.resume (sticky (transition ((programBody p q).emit []))))
          ([],some (encode s))) := by
  rw [cuts, Pulls.history, Pulls.history, runs (sim p q)]
  rfl

end StreamBlocks.Ordinary
