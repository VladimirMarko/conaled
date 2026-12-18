import Weights

set_option autoImplicit false
set_option warningAsError true
namespace StreamBlocks.Pull.LibraryChoice
open FirstOrderCompiler

def compileWith {t : Ty} (a : Nat × Nat) (l : Reduction (project a).left t) :=
  generate (optimize (project a) l (retainLoop _))

theorem correct {t : Ty} (a : Nat × Nat) (l : Reduction (project a).left t)
    (ns : List Nat) :
    let code := compileWith a l
    ns.foldl (Pulls.resume (sticky code.step)) ([],some code.beginAt) =
      Prod.map id (Option.map (projectAt (project a) l (retainLoop _)))
        (ns.foldl (Pulls.resume (sticky (project a).tick)) ([],some (project a).beginAt)) :=
  small_replay _ _ _ ns

def selected (a : Nat × Nat) := offer a (multiples 3 (some 62))

theorem meaning (a : Nat × Nat) :
    let code := compileWith a (selected a)
    Progress.Sequence.meaning code.step code.beginAt = (project a).ideal :=
  small_sequence _ _ _

theorem no_sum (a : Nat × Nat) (f : Nat → Nat)
    (h : ∀ z, f (total z) = total (applyTo (project a).left.update z)) : False :=
  absurd ((show f 1 = 2 from h (1,0)).symm.trans (show f 1 = 4 from h (0,1))) (by decide)

theorem no_first (a : Nat × Nat) (f : Nat → Nat)
    (h : ∀ z, f ((selected a).project z) = z.1) : False :=
  absurd ((show f 2 = 2 from h (2,0)).symm.trans (show f 2 = 0 from h (0,1))) (by decide)

def runAt (n : Nat) :=
  let code := compileWith (0,0) (selected (0,0))
  Pulls.run (sticky code.step) (some code.beginAt) n

theorem pending : runAt 5 = ([(0,0)],some (show V (layout .base two) from
    ((14,(1,1)),(1,6)))) := by
  have h := correct (0,0) (selected (0,0)) [2,0,3]
  dsimp only at h
  rw [Pulls.history, Pulls.history] at h
  exact h.trans (by rfl)

theorem finished : runAt 13 = ([(0,0),(6,3),(30,6)],none) := by
  have h := correct (0,0) (selected (0,0)) [5,7,1]
  dsimp only at h
  rw [Pulls.history, Pulls.history] at h
  exact h.trans (by rfl)

/-- Ordinary hand calculation, directly on coordinates. -/
def manual (left right : Nat × Nat) (held : Option Nat) :
    Nat → List (Nat × Nat)
  | 0 => []
  | n+1 =>
    match held with
    | none =>
      let x := left.1 + 2 * left.2
      if x < 62 then manual (2 * left.2, left.1 + left.2 + 1) right
        (if x % 3 = 0 then some x else none) n else []
    | some x =>
      let y := right.1 + right.2
      if y < 8 then
        let rest := manual left (right.2, right.1 + 1)
          (if y % 3 = 0 then none else some x) n
        if y % 3 = 0 then (x,y) :: rest else rest
      else []

#guard (List.range 15).all fun n => (runAt n).1 == manual (0,0) (0,0) none n
#eval logCase "rich" (generate (project (0,0)))
#eval logCase "small" (compileWith (0,0) (selected (0,0)))

end StreamBlocks.Pull.LibraryChoice
