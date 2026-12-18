import Admission
import InterpretClock
import ReadClock
import Examples.ConstantSheafStreams

set_option autoImplicit false
set_option warningAsError true

namespace Bounded

def clock : Comparison Unit CounterZip.Place Position :=
  ⟨rich,tick,shrink,clock_square⟩

private theorem service_replay (w : List Command) :
    run inspect (unfoldAt (serve tick) (some start)) w =
      Prod.map id (unfoldAt (serve tick)) (run (serve tick) (some start) w) :=
  replay _ _

private theorem branch_cut (s : CounterZip.Place) (w : List Command) :
    run (serve tick) (some (shrink s)) w =
      Prod.map id (Option.map shrink) (run (serve rich) (some s) w) :=
  cuts clock.closable.law (some s) w

private theorem observed (s : CounterZip.Place) :
    unfoldAt (serve tick) (some (shrink s)) = unfoldAt (serve rich) (some s) :=
  congrFun all_commands (some s)

private theorem unary (s : CounterZip.Place) :
    Stream'.corec' (fun t => tick t ()) (shrink s) =
      Stream'.corec' (fun t => rich t ()) s := all_pulls s

private theorem two_pairs :
    ((budget start 7).1.filterMap emitted) = [(0,0),(2,3)] :=
  congrArg Prod.fst (progress 1)

private theorem recurrent :
    CounterZip.counter (mutualClock 3) = (3,mutualClock 4) := feeds 3

private theorem finite_request :
    clock.closable.ask none (some CounterZip.paused) (.word [.pull]) =
      .ok ([.output (2,3)],some ⟨3,4,none⟩) := rfl

private theorem missing :
    ¬ ∃ x, clock.closable.ask none (some CounterZip.start) .whole = .ok x := by
  rintro ⟨_,h⟩
  cases h

private theorem present :
    clock.closable.ask (some ⟨installed Command⟩) (some CounterZip.start) .whole =
      .ok (unfoldAt (serve rich) (some CounterZip.start)) :=
  congrArg Except.ok (observed CounterZip.start)

private theorem starves :
    ¬ Progress.Terminates CounterZip.blocked CounterZip.paused := CounterZip.silent

private theorem conservative :
    SquareKit.GuardedStreamCompiler.guarded Feedback.ignore = false ∧
      SquareKit.GuardedStreams.Guarded
        (SquareKit.GuardedStreamCompiler.denote (Feedback.semantics Nat) Feedback.ignore) :=
  Feedback.conservative

open Examples.ConstantSheafStreams CategoryTheory.Limits
private theorem missing_lift : ¬ Nonempty (IsTerminal transportedCoalgebra) :=
  transported_not_final

private theorem branch_stream (x : Progress.Stream Command) (n : Nat) :
    (run (serve tick) (some start) (Progress.prefixOf x n)).1 =
      Progress.prefixOf (Progress.runStream (serve tick) (some start) x) n :=
  streamed _ _ _ _

/-- Restricting command histories to pulls loses the close branch. -/
def onlyPulls (b : Behavior Command Reply) (n : Nat) :=
  b (List.replicate n .pull) .pull

def insensitive : Step Position Command Reply := fun s _ => tick s ()

theorem hidden :
    onlyPulls (unfoldAt (serve tick) (some start)) = onlyPulls (unfoldAt insensitive start) ∧
    unfoldAt (serve tick) (some start) ≠ unfoldAt insensitive start := by
  constructor
  · suffices h : ∀ n s, onlyPulls (unfoldAt (serve tick) (some s)) n =
        onlyPulls (unfoldAt insensitive s) n from funext fun n => h n _
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih =>
      intro s
      simp only [onlyPulls,unfoldAt,List.replicate_succ,run]
      exact ih (tick s ()).2
  · intro h
    have wrong : Reply.ended = .quiet := congrFun (congrFun h []) .close
    contradiction

private theorem explicit_rule :
    Square (serve rich) (serve tick) (Option.map shrink) := by
  rintro (_|s) (_|_) <;> try rfl
  simp [serve,clock_square s (),Prod.map]

private theorem explicit_service :
    unfoldAt (serve tick) ∘ Option.map shrink = unfoldAt (serve rich) :=
  unique _ _ (composite explicit_rule)

private theorem no_fixed_cut :
    ∃ a b : Behavior Unit Reply, a ≠ b ∧ ∀ w : List Unit, w.length ≤ 6 → a w () = b w () :=
  later 6

private theorem direct_service (s : CounterZip.Place) (w : List Command) (i : Command) :
    unfoldAt (serve tick) (some (shrink s)) w i = unfoldAt (serve rich) (some s) w i :=
  (determines _ _).mp (observed s) w i

private theorem no_rule : ¬ ∃ x, clock.check none .whole = .ok x := clock.refused
private theorem fallback (w : List Command) :
    ∃ x, clock.closable.check none (.word w) = .ok x := clock.closable.bounded w

#eval match clock.closable.ask none (some CounterZip.start) .whole with
  | .error reason => reason
  | .ok _ => "unexpected admission"
#eval match clock.closable.ask none (some CounterZip.paused) (.word [.pull]) with
  | .error reason => reason
  | .ok value => reprStr (show List Reply × Option Position from value)
end Bounded
