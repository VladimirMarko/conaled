import Meeting

set_option autoImplicit false
set_option warningAsError true
namespace Realize
open Promises Segment Examples.JointChoices Examples.ExecutionChoices OracleComputation

def packet : Packet := ⟨[false,true],[true],[false]⟩

/-- The hand route uses left association and a local count. -/
def manual : Solution false forward ⟨5,1,some .raw⟩ :=
  ⟨.app (.app .c .a) .b,byHand,rfl,by decide⟩

private theorem hand :
    run (decode forward manual.wiring) packet = [false,false,true,true] ∧
    (∀ i, Tagged i → Fields (input false i) (run (decode forward manual.wiring) i)) :=
  ⟨rfl,fun i h => (meets manual i h).1⟩

private theorem stack_hand (s : Word) :
    execute forward (decode forward manual.wiring) s (read s packet.x) (read s packet.y)
      (read s packet.z) [] () = (read s (directWord false packet),()) :=
  ordinary manual s packet [] ()

private theorem gate_hand (s : Word) :
    manual.wiring.fold (forward.op s) (read s packet.x) (read s packet.y) (read s packet.z) =
      read s (directWord false packet) :=
  backward_law manual s packet

private theorem swapped_context (i : Packet) :
    run (plug (.app .c .a) .b .c .a) i = i.x ++ i.y :=
  splice (.app .c .a) .b .c .a i

private theorem tag_loss :
    ¬∃ f : Nat → Word, ∀ i, Tagged i → Fields (input true i) (f i.x.length) :=
  collapsed_input true

private theorem missing :
    eager 3 ∈ SquareKit.RelationTransport.requirement
      (fun p r => Measured p r (fun _ => Part.none)) ∅ ∧
    ¬(Plan.result (fun _ => Part.none) (eager 3)).Dom :=
  no_delivery 3

private theorem first_count :
    Costed remote 2 1 ∧ ¬ Costed remote 2 0 ∧ Costed byHand 2 0 := by
  simp only [budget_iff]
  decide

private theorem bad_link :
    OracleComputation.eval twice (finish .project (source .ask)) 0 ≠ Part.some 2 :=
  (equal_answers 0).2

/-- Executable interpreter for just the three linked count recipes. -/
def atBoundary (query : Nat → Nat) (p : Producer) (n : Nat) : Nat :=
  match p with
  | .ask => query n
  | .localAdd => n.succ.succ
  | .checkpoint => Nat.pair (query n) n.succ

def countWith (query : Nat → Nat) (z : Choice) (n : Nat) : Nat :=
  let m := atBoundary query z.val.1 n
  match z.val.2 with
  | .project => m.unpair.1
  | .raw => m

def plusTwo (n : Nat) := n + 2

theorem matches_code (z : Choice) (n : Nat) :
    OracleComputation.eval twice (source z.val.1) n =
      Part.some (atBoundary plusTwo z.val.1 n) ∧
    OracleComputation.eval twice (code z) n = Part.some (countWith plusTwo z n) := by
  rw [(linked z n).1,(linked z n).2]
  rcases z with ⟨⟨p,r⟩,h⟩
  cases p <;> cases r <;> first | contradiction | simp [boundary,countWith,atBoundary,plusTwo]

def display {t : Bool} {k : Provider} {l : Limits} (a : Solution t k l) :
    Word × Nat × List String :=
  let e := decode k a.wiring
  (run e packet,countWith plusTwo a.count packet.x.length,k.listing e)

private theorem replaced :
    (display manual).2.1 = 4 ∧
    OracleComputation.eval twice (code manual.count) 2 = Part.some (display manual).2.1 :=
  ⟨rfl,(matches_code manual.count 2).2⟩

#eval display manual
#eval directWord true packet
end Realize
