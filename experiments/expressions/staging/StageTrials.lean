import OpenStage
import StageSearch
import Controls

set_option autoImplicit false
set_option warningAsError true
namespace Staging
open StreamBlocks StreamBlocks.Pull Optimization.Joint FirstOrderCompiler StackMachine

def hot : Profile := ⟨531,12,0,1,1,2⟩
def busy : Profile := ⟨11,4,32,11,1,2⟩
def slow := {busy with lookup := 12}
def scarce := {busy with calls := 1, reads := 1}

private theorem scope_size :
    fast.body.size = hot.body ∧ (compileCode cell []).instructions = busy.body := by
  decide +kernel

private theorem picked :
    seek (.pulls 6) machine hot 4 = .found (.peel 6) ∧
    seek .row machine busy 4 = .found .materialize ∧
    seek .row machine slow 4 = .found .ordinary := by decide +kernel

private theorem best :
    ∀ r ∈ (choices .row machine).take 4, allowed .row machine r = true →
      (quote .row busy .materialize).total ≤ (quote .row busy r).total :=
  (ranked picked.2.1).2

private theorem checked_cost :
    hot.calls * dispatch hot.invoke fast.schedule = (quote (.pulls 6) hot (.peel 6)).use :=
  charged hot 6 machine (.peel 6)

private theorem sparse_loss :
    allowed .row machine .materialize = true ∧
    (quote .row scarce .ordinary).total < (quote .row scarce .materialize).total := by
  decide +kernel

private theorem timeout_vs_miss :
    seek .row machine busy 1 = .unknown ∧
    seek .row machine busy 2 = .found .ordinary ∧
    fallback (seek .row machine busy 1) = .ordinary ∧
    (quote .row busy .materialize).total < (quote .row busy .ordinary).total := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    (table_saves busy).mpr (by decide +kernel)⟩

private theorem refuse :
    allowed .row {machine with lookup := false} .materialize = false ∧
    replay .row {machine with lookup := false} .materialize = .ordinary ∧
    replay (.pulls 6) machine (.peel 7) = .ordinary ∧
    replay (.pulls 6) machine .duplicate = .ordinary ∧
    driver 6 {machine with expansion := 0} (.peel 6) = .loop 6 ∧
    driver 6 {machine with growth := 2} (.peel 6) = .loop 6 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem unsupported (t : Target) (f : Fn .base .base) (x : Nat) :
    replay .opaque t .materialize = .ordinary ∧ invoke (compileCode f []) x = applyTo f x := by
  exact ⟨by simp [replay,allowed],ordinary_eq f x⟩

/-- Duplicating a silent call changes the continuation despite equal deliveries. -/
private theorem extra_pull :
    let wrong := (stream block 7 machine .ordinary).call argument
    wrong.1 = (fast.call argument).1 ∧ wrong.2 ≠ (fast.call argument).2 := by
  dsimp only
  rw [checkpoint,stream_eq]
  decide +kernel

private theorem never_yields (n : Nat) (t : Target) (r : Trace) :
    ¬ Progress.Terminates CounterZip.blocked CounterZip.paused ∧
    (Driver.run CounterZip.blocked CounterZip.paused (driver n t r)).1 = [] := by
  refine ⟨CounterZip.silent,?_⟩
  rw [driver_eq]
  have h (s : CounterZip.State) :
      (Pulls.run CounterZip.blocked ⟨Projects.P_Twin.user_halves 3,s,some 2⟩ n).1 = [] := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => exact ih (CounterZip.counter s).2
  exact h _

def showQuote (j : Job) (p : Profile) : String :=
  let v := seek j machine p 4
  let c := replay j machine (fallback v)
  let b := quote j p c
  s!"{repr v} {[b.build,b.setup,b.use,b.total,(quote j p .ordinary).total]}"

/-- A partial unfold keeps a recursive suffix. Search only chooses a trace.
Construct the artifacts once before iterating over dynamic arguments. -/
def repeatedTrials : Except String (Nat × Nat) := do
  let chosen := fallback (seek (.pulls 6) machine hot 4)
  let compiled := stream block 6 machine chosen
  let partialCode := stream block 6 {machine with growth := 2} (.peel 2)
  let ordinaryStream := stream block 6 machine .ordinary
  let mut delivered := 0
  for i in [:12] do
    let x : Position := ⟨(i,0),(0,1),if i % 3 = 0 then some 5 else none⟩
    let expected := Prod.map id (Option.map save) (Pulls.run (sticky block.tick) (some x) 6)
    unless compiled.call x == expected && partialCode.call x == expected &&
        ordinaryStream.call x == expected do throw "cursor"
    delivered := delivered + expected.1.length
  let staged := specialize cell machine (fallback (seek .row machine busy 4))
  let direct := specialize cell machine .ordinary
  let mut total := 0
  for i in [:4] do
    let keys := (List.finRange 8).map fun j => j + (⟨i % 8,by omega⟩ : Fin 8)
    let expected := keys.map fun j => 2*j.val + 1
    unless staged.call keys == expected && direct.call keys == expected do throw "row"
    total := total + expected.sum
  return (delivered,total)

#eval do
  match repeatedTrials with
  | .ok x => IO.println x
  | .error msg => throw (IO.userError msg)
#eval fast.call ⟨(0,0),(1,1),none⟩
#eval cached.call [7,0,4]
#eval showQuote (.pulls 6) hot
#eval showQuote (.pulls 6) {hot with calls := 1}
#eval showQuote .row busy
#eval showQuote .row slow
#eval showQuote .row scarce

end Staging
