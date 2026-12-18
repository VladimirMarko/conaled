import Examples.Simultaneous
import Examples.CommandClock
import Examples.CommandChange
import Examples.Nested
import Examples.ProducerFusion

namespace Examples.CodataComparison
open SquareKit.FiniteService CommandDriver
open Progress.Sequence (Simulates)

/-- One bit clocks one transition. Keep stop, silence and yield distinct. -/
def pulse {S : Type} (p : Progress.Sequence.Step S Nat) :
    Step (Option S) Bool (Option (Option Nat))
  | none, _ => (none,none)
  | some s, _ => match p s with
    | .inl none => (none,none)
    | .inr t => (some none,some t)
    | .inl (some (y,t)) => (some (some y),some t)

theorem pulse_square {S T : Type} {p : Progress.Sequence.Step S Nat}
    {q : Progress.Sequence.Step T Nat} {f : S → T} (h : Simulates p q f) :
    Square (pulse p) (pulse q) (Option.map f) := by
  rintro (_|s) b
  · rfl
  simp only [pulse, Option.map, h s]
  rcases p s with (_|⟨a,z⟩)|z <;> rfl

def logEvents {S : Type} (_ : S) (es : List (Option (Option Nat))) (b : Bool) := (es,b)

open NestedRows in
theorem shared (len value : Expr) :
    Square (reference CommandClock.schedule
      (pulse (rows (denote len) (denote value))) logEvents)
      (driver CommandClock.schedule (pulse (emit len value)) logEvents)
      (Prod.map (Option.map encode) id) :=
  lower _ (pulse_square (simulation len value)) _ _ (fun _ => rfl)

open NestedRows in
example : (driver CommandClock.schedule (pulse (emit arg inc)) logEvents
    (some (.fetch [1]), false) (.pull 5)).1 =
      ([some none,some none,some (some 2),some none,none],false) := rfl

open FirstOrderCompiler
abbrev Pair := Ty.prod .base .base
def seed : Term Op [] Pair :=
  .pair (.prim (.lit 0) .unit) (.prim (.lit 0) .unit)

def update : Term Op [.unit,Pair] (.prod Pair Pair) :=
  let z := Term.var (.there .here : Var [.unit,Pair] Pair)
  .pair z (.pair (.snd z) (.prim .inc (.fst z)))

/-- Compare stack execution against the modular solution at every tick. -/
theorem clock :
    Progress.Feedback.output ((StreamBlocks.clock seed update).realize scalar)
      (fun _ => ()) = Simultaneous.clock Nat.succ 0 := by
  rw [StreamBlocks.clock_correct]
  have h (i : Nat) :
      Progress.Feedback.state (ReactiveCompiler.source scalar seed update) (fun _ => ()) i =
        Simultaneous.clock Nat.succ 0 i := by
    induction i with
    | zero => exact (congrFun (Simultaneous.clock_eq Nat.succ 0) 0).symm
    | succ i ih =>
      rw [Progress.Feedback.state, ih]
      exact (congrFun (Simultaneous.clock_eq Nat.succ 0) (i+1)).symm
  funext i
  exact h i

open SelectedFixedPoint IndexedPartialComputation CertificateLoop in
theorem eliminated {P : Type} (e : P → Bool) (s : P → Nat) :
    solution (outer (worker (functional e s)) relay) = meaning e s := by
  rw [collapse, solution_eq_meaning]

/- The compiled size expression supplies a parameter. The worker and
solver still live in the ordered model. -/
open SelectedFixedPoint IndexedPartialComputation CertificateLoop in
theorem selected_size (e : Nat → Bool) (size : NestedRows.Expr) :
    HEq (solution (outer (worker (functional e (NestedRows.lower size))) relay))
      (solution (coupled (worker (functional e (NestedRows.denote size))) relay)).1 := by
  have h : NestedRows.lower size = NestedRows.denote size := funext (NestedRows.lower_eq size)
  rw [h, eliminated, selected]

open SquareKit.ProducerFusion ProducerFusion in
example :
    stored Nat.succ even digit 0 [1,3,1,2,5] = (2426, ⟨9,6,15,14⟩) ∧
    fused Nat.succ even digit 0 [1,3,1,2,5] = (2426, ⟨0,6,6,14⟩) :=
  ⟨rfl,rfl⟩

end Examples.CodataComparison
