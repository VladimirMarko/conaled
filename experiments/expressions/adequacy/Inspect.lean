import Orders
import Delivery

set_option autoImplicit false
set_option warningAsError true
namespace Promises
open Progress Segment

def count : Coalgebra Nat Nat := fun n => (n,n+1)

theorem expected (a n : Nat) : unfold count a n = List.range' a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [unfold,count,ih,List.range']

theorem delays (n : Nat) :
    Delivers (guarded count) 0 (List.range' 0 n) n n ∧
    Delivers (paused count) (false,0) (List.range' 0 n) (false,n) (2*n) := by
  have step (a : Nat) : advance count a n = a+n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp [advance,count,ih]; omega
  simpa [expected,step] using guarded_paused_progress count 0 n

theorem collapsed :
    Ensures (Fits 2) (fun i => Set.image List.length {w | Windows requested i w})
      (fun i => Set.image List.length {w | Fields i w}) ∧
    ¬ Ensures (Fits 2) (Windows swapped) Fields :=
  ⟨forget List.length (checks 2).2.1,fun h => violation.2.2 (h _ violation.1 _ violation.2.1)⟩

theorem unique_order (cap : Nat) (i : Packet) (hi : Fits cap i) :
    ∃! w, Windows requested i w :=
  ⟨_,(checks cap).1 i hi, fun w h => (reflect requested i w).mp h⟩

private theorem installed (s : Word) :
    execute backward swapped s (read s sample.x) (read s sample.y) (read s sample.z) [] () =
      (read s [true,false],()) :=
  compiled backward s sample

/-- Each fixture names its own checked claim. The messages are presentation. -/
def showWith {P : Prop} (_ : P) (line : String) := IO.println line

def words : IO Unit := do
  showWith (And.intro (unique_order 2) (checks 2).2.1) "requested unique on Fits, all fields recoverable"
  showWith vacuous "empty domain missing feasible input, coverage vacuous"
  showWith impossible "impossible no answer at x=0 y=1 z=empty cap=2"
  showWith permissive "length allows both 01 and 10, missing order and uniqueness"
  showWith violation "swapped fails first x bit at x=0 y=1 z=empty cap=2"
  showWith (lost 2) "length view hides swap on all fitting inputs"
  let bits : List Word := [[],[false],[true],[false,false],[false,true],[true,false],[true,true]]
  for z in bits do
    for x in bits do
      for y in bits do
        let i : Packet := ⟨x,y,z⟩
        if size i ≤ 2 then
          IO.println s!"words {repr x} {repr y} {repr z} {repr (run requested i)} {repr (run swapped i)}"

def streams : IO Unit := do
  showWith (both count 0) "guarded and paused productive, exact ordered prefixes"
  showWith (starvation count 0) "mute satisfies conditional accuracy, no answer at length 1"
  for n in [:6] do
    showWith (delays n) s!"count {repr (unfold count 0 n)} {n} {2*n}"

end Promises

def main (args : List String) : IO Unit :=
  match args with
  | ["words"] => Promises.words
  | ["streams"] => Promises.streams
  | _ => throw (IO.userError "expected words or streams")
