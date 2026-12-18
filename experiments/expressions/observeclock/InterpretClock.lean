import Behaviors
import Schedule
import Feedback
import Applications.Progress.Processors

set_option autoImplicit false
set_option warningAsError true

namespace Bounded
open CounterZip Projects.P_Twin

def shrink (s : Place) : Position :=
  let z := project s
  ⟨z.left,z.right,z.held⟩

def record {T : Type} : Sum (State × T) T → Reply × T
  | .inl (v,t) => (.output v,t)
  | .inr t => (.quiet,t)

def rich : Step Place Unit Reply := fun s _ => record (program 2 3 s)

private def pack (s : Small) : Position := ⟨s.left,s.right,s.held⟩

private theorem lean_step (s : Small) :
    tick (pack s) () = Prod.map id pack (record (schedule 2 3 s)) := by
  rcases s with ⟨a,b,_|v⟩
  · rfl
  · simp only [pack,tick,schedule]
    split <;> rfl

theorem clock_square : Square rich tick shrink := by
  intro s _
  rw [show shrink s = pack (project s) from rfl,lean_step,match_step]
  unfold rich
  cases program 2 3 s <;> rfl

/-- Construct the mutually guarded pair whose two coordinates supply the sum. -/
def mutualClock :=
  Feedback.result (.delay (0,0) (.app (fun t : Nat × Nat => (t.2,t.1+1)) .recur))
    rfl (0,0)

theorem mutual_eq :
    Feedback.Cross (0,0) id Nat.succ (Feedback.lift Prod.fst mutualClock)
      (Feedback.lift Prod.snd mutualClock) ∧ mutualClock = user_halves := by
  constructor
  · exact (Feedback.projected (0,0) id Nat.succ mutualClock).mp
      (Feedback.solves _ rfl (0,0))
  · exact Feedback.agrees _ rfl (0,0) user_halves
      (Feedback.from_step (0,0) (fun t => (t.2,t.1+1)) user_halves rfl user_square)

theorem feeds (n : Nat) :
    counter (mutualClock n) = (n,mutualClock (n+1)) := by
  rw [mutual_eq.2]
  exact CounterZip.tick n

def traceAt {T : Type} (p : Step T Unit Reply) (s : T) : Stream' Reply :=
  fun n => unfoldAt p s (List.replicate n ()) ()

theorem stream_eq {T : Type} (p : Step T Unit Reply) :
    traceAt p = Stream'.corec' (fun t => p t ()) := by
  apply Progress.Describes.unique
  intro t
  refine ⟨rfl,?_⟩
  funext n
  change unfoldAt p t (List.replicate (n+1) ()) () = _
  rw [List.replicate_succ]
  rfl

theorem all_pulls (s : Place) :
    Stream'.corec' (fun t => tick t ()) (shrink s) =
      Stream'.corec' (fun t => rich t ()) s := by
  rw [← stream_eq tick,← stream_eq rich]
  exact congrArg (fun b n => b (List.replicate n ()) ()) (congrFun (coinduct clock_square) s)

theorem all_commands :
    unfoldAt (serve tick) ∘ Option.map shrink = unfoldAt (serve rich) :=
  coinduct (serve_square clock_square)

def emitted : Reply → Option State
  | .output v => some v
  | _ => none

private theorem delivery (s : Place) (n : Nat) :
    Prod.map (List.filterMap emitted) id (run rich s (List.replicate n ())) =
      Pulls.run (program 2 3) s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, run, Pulls.run]
    unfold rich
    rcases h : program 2 3 s with ⟨v,t⟩|t
    · exact congrArg (fun r => (v :: r.1,r.2)) (ih t)
    · exact ih t

theorem budget_eq (s : Place) (n : Nat) :
    Prod.map (List.filterMap emitted) id (budget (shrink s) n) =
      Prod.map id shrink (Pulls.run (program 2 3) s n) := by
  rw [budget,cuts clock_square,← delivery]
  rfl

theorem progress (n : Nat) :
    Prod.map (List.filterMap emitted) id (budget start (2+5*n)) =
      ((List.range (n+1)).map (answer 2 3),shrink (afterPair 2 3 n)) := by
  change Prod.map _ id (budget (shrink CounterZip.start) _) = _
  rw [budget_eq,Pulls.complete (delivers 2 3 n (by decide) (by decide))]
  rfl

variable {I S O : Type}

theorem replies (p : Step S I O) (s : S) (w : List I) :
    (run p s w).1 = Progress.runList p s w := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => simp only [run,Progress.runList,ih]

theorem streamed (p : Step S I O) (s : S) (input : Progress.Stream I) (n : Nat) :
    (run p s (Progress.prefixOf input n)).1 =
      Progress.prefixOf (Progress.runStream p s input) n :=
  (replies p s _).trans (Progress.runStream_prefix p s input n).symm

end Bounded
