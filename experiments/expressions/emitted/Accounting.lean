import Run

namespace StreamBlocks
open FirstOrderCompiler StackMachine CounterZip Ordinary

set_option autoImplicit false
set_option warningAsError true

variable {a : Ty}

def applyTick (k : Tick a) : Progress.Sequence.Step (Val Nat a) State := fun v =>
  unpackAt a (k.execute denote test (((),v),())).1.1

def erase (r : Scores × Option (Val Nat a)) := (r.1.labels.toList,r.2)

theorem idle (k : Tick a) (n : Nat) :
    Pulls.run (sticky (applyTick k)) none n = ([],none) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem drive_eq (k : Tick a) (n : Nat) (r : Scores × Option (Val Nat a)) :
    erase (drive k n r) = Pulls.resume (sticky (applyTick k)) (erase r) n := by
  induction n generalizing r with
  | zero => simp [erase,drive,Pulls.resume,Pulls.run]
  | succ n ih =>
    rcases r with ⟨x,_|v⟩
    · simp [drive,Pulls.resume,erase,idle]
    rw [drive]
    simp only [Pulls.resume, show erase (a := a) (x,some v) = (x.labels.toList,some v) from rfl, Pulls.run, sticky, applyTick, (erases _ _).1]
    rcases h : unpackAt a (k.execute denote test (((),v),())).1.1 with (_|⟨y,t⟩)|t
    · simp [erase,idle,collect]
    · simp only [ih]
      simp [Pulls.resume,erase,collect]
    · simp only [ih]
      rfl

theorem drive_history (k : Tick a) (ns : List Nat) (r : Scores × Option (Val Nat a)) :
    erase (ns.foldl (fun v n => drive k n v) r) =
      ns.foldl (Pulls.resume (sticky (applyTick k))) (erase r) := by
  induction ns generalizing r with
  | nil => rfl
  | cons n ns ih => rw [List.foldl_cons, List.foldl_cons, ih, drive_eq]

end StreamBlocks
