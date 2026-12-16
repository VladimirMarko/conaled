import Main
import Embed

namespace Quotes
open Starter

def replay (p : Registers.Pair) : Word :=
  List.replicate (run (Registers.lengths p) (embed (Registers.select 0 1))) true

theorem replay_eq (p : Registers.Pair) : replay p = Registers.entry.execute p := by
  unfold replay
  rw [run_embed]
  rfl

def transported : AuthorProject.Entry Registers.Pair Word :=
  ⟨replay, Registers.expected, fun p => by
    rw [replay_eq]
    exact Registers.entry.correct p, parsePair, display⟩

theorem replay_installed (p : Registers.Pair) :
    transported.execute p =
      List.replicate (Registers.formula p.1.length p.2.length) true :=
  transported.correct p

theorem replay_empty : transported.display (transported.execute ([], [])) = "-" := rfl

theorem replay_eleven :
    transported.display (transported.execute ([true,false,true], [true])) = "11111111111" := rfl

theorem replay_two :
    transported.display (transported.execute ([true], [])) = "11" := rfl

#check @value_embed
#check @run_embed
#check @replay_installed
#print axioms value_embed
#print axioms run_embed
#print axioms replay_eq
#print axioms replay_installed
#print axioms replay_empty
#print axioms replay_eleven
#print axioms replay_two
#eval AuthorProject.run transported ["-", "-"]
#eval AuthorProject.run transported ["101", "1"]
#eval AuthorProject.run transported ["1", "-"]
end Quotes
