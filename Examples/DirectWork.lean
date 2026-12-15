import Examples.DirectTransitions
import Examples.CodeWork

/-! Replay the checked-product comparison on the same machines.
Cross the limb boundary separately without building the dictionary. -/
namespace Examples.DirectWork
open Examples.RecognitionWork Examples.CodeWork Examples.OrderedRecognition Letter
open LanguageDerivatives Incremental.Ordered Examples.TransitionCodes Examples.DirectTransitions
open DirectTransitions.Count
variable {M : Type} [Monoid M] {q : Nat}

structure Price where
  emit : Nat
  join : Nat
  finish : Nat

def directBill (rate : Price) (n : Nat) (c : Counts) : Nat :=
  let j := n-1
  let o := c.edits+1
  let shape := 3*n + 3*max 1 (n+j) + j + 2*c.edits + 8*c.joins + 2*o
  shape + rate.emit*(max 1 n+c.edits) + rate.join*(j+c.joins) + rate.finish*o

def priceCounter : Price := ⟨2,4,2⟩
def priceLamp (r : Nat) : Price :=
  let p := (r+63)/64
  ⟨2+p,3+5*p,8⟩

private theorem compare_lamps (c : Counts) (h : c.joins = 8*c.edits) :
    392746 + bill 256 c < directBill (priceLamp 4) 256 c ↔ 6977 ≤ c.edits := by
  simp [bill,directBill,h,priceLamp]
  omega

private theorem compare_counter (c : Counts) (h : c.joins = 8*c.edits) :
    26506 + bill 256 c < directBill priceCounter 256 c ↔ 1515 ≤ c.edits := by
  simp [bill,directBill,h,priceCounter]
  omega

def runTrial (m : Machine Letter (Fin q)) (s : Fin q) (f : Letter → M)
    (act : M → Fin q → Fin q) (rate : Price)
    (xs : List Letter) (ps : List (Nat × Letter)) : Except String (List Nat) := do
  let c ← compareRuns m s xs ps
  let mut w := xs
  let mut t := Segment.prepare f xs
  let mut joins := 0
  unless m.nullable (act t.effect s) == m.run s xs do throw "start"
  for (i,a) in ps do
    w := w.set i a
    let z := Segment.replace f a t i
    joins := joins + z.joins
    t := z.tree
    unless m.nullable (act t.effect s) == m.run s w do throw "edit"
  unless joins == c.joins do throw "joins"
  return [q,xs.length,c.edits,joins,directBill rate xs.length c] ++ costs xs.length q c

def trials : Except String (List (List Nat)) := do
  let long := List.replicate 256 keep
  let short := List.replicate 16 keep
  let early := switchAt 0
  let base := runTrial toggle 0 count Count.apply priceCounter
  let run := fun k => runTrial (counter k) 0 count Count.apply priceCounter
  let extra := fun n => runTrial (padded 0 n) 0 count (@extend 2 n) {priceCounter with finish := 4}
  let lights := fun r => runTrial (lamps (r+1)) 0 lamp applyLamp (priceLamp (r+1))
  let directRows ← pure [
    ← base [] [], ← base [reset,keep] edits, ← base short early,
    ← base long early, ← base long (switchAt 255), ← base (long.set 1 reset) early,
    ← base long (List.replicate 32 (0,keep)), ← run 1 long early, ← run 7 long early,
    ← run 31 long early, ← run 7 short early, ← extra 30 long early, ← extra 62 long early,
    ← run 7 long (List.replicate 4 early).flatten, ← lights 3 long early]
  let prior ← Examples.CodeWork.report
  unless prior.length == directRows.length do throw "length"
  let mut result := []
  for a in directRows, b in prior do
    unless a.take 3 == b.take 1 ++ (b.drop 2).take 2 && a.drop 5 == b.drop 7 do throw "reference"
    result := (a ++ (b.drop 5).take 2) :: result
  return result.reverse ++ [← lights 63 long early, ← lights 64 long early]

def crossing : Except String (List Nat) := do
  let m := lamps 65
  let xs := List.replicate 64 reset ++ [keep]
  let ps := [(64,advance),(0,advance),(64,reset),(0,reset)]
  let mut t := Segment.prepare (@lamp 65 _) xs
  let mut word := xs
  let mut answers := [applyLamp t.effect 128]
  unless applyLamp t.effect 128 == word.foldl m.next 128 do throw "initial state"
  for (i,a) in ps do
    t := (Segment.replace (@lamp 65 _) a t i).tree
    word := word.set i a
    unless applyLamp t.effect 128 == word.foldl m.next 128 do throw "repaired state"
    answers := applyLamp t.effect 128 :: answers
  let visits := answers.reverse.map Fin.val
  let costs ← runTrial m 128 lamp applyLamp (priceLamp 65) xs ps
  return visits ++ costs

def display : IO Unit := do
  match trials, crossing with
  | .ok rows,.ok last =>
    for row in rows do IO.println s!"{row}"
    IO.println s!"crossing {last}"
  | .error e,_ | _,.error e => throw (IO.userError e)

open Sequences.OrderedSummary

private theorem shifted_pair :
    let pre := summary (@lamp 65 _) (List.replicate 64 reset)
    applyLamp (summary lamp (List.replicate 64 reset ++ [advance])) (128 : Fin (65*2)) =
      applyLamp (lamp advance) (applyLamp pre 128) := by
  dsimp only
  rw [lamp_append]
  rw [summary_singleton]

private theorem reset_after (l : List Letter) (s : Fin 8) :
    apply (summary count (l ++ [reset])) s = 0 := by
  rw [counter_append]
  rw [summary_singleton]
  rfl

private def answer (f : Letter → M) (g : M → Bool) (w : List Letter) (ps : List (Nat × Letter)) :=
  let op := observe f g
  op.observe (op.replay (op.init w) ps)

private theorem compare_history (w : List Letter) (ps : List (Nat × Letter)) :
    answer lamp (fun z => (lamps 4).nullable (applyLamp z 0)) w ps =
      answer (letter (lamps 4)) (accept (lamps 4) 0) w ps ∧
    answer count (fun z => (counter 7).nullable (apply z 0)) w ps =
      answer (letter (counter 7)) (accept (counter 7) 0) w ps ∧
    answer count (fun z => (padded 0 30).nullable (@extend 2 30 z 0)) w ps =
      answer (letter (padded 0 30)) (accept (padded 0 30) 0) w ps ∧
    answer count (fun z => toggle.nullable (apply z 0)) w ps =
      answer (letter toggle) (accept toggle 0) w ps :=
  ⟨(lamp_history (r := 4) 0 w ps).trans (recognition _ _ _ _).symm,
   (counter_history 7 0 w ps).trans (recognition _ _ _ _).symm,
   (padded_history 0 30 0 w ps).trans (recognition _ _ _ _).symm,
   (toggle_history 0 w ps).trans (recognition _ _ _ _).symm⟩
end Examples.DirectWork
