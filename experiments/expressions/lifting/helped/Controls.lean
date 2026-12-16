import AuthorFile_Client

set_option autoImplicit false
set_option warningAsError true

namespace Registers.Tests
open Projects.P_Client

theorem installed (w : Starter.Word × Starter.Word) :
    entry_halve.execute w =
      (let x := w.1.length
       let z := 2 * (x / 2) + w.2.length
       List.replicate (2 * (2 * (z / 2) + x % 2) + (2 * (z % 2) + z)) true) :=
  entry_halve.correct w

/-- Reverse only the outer unpack assignment. Both children still use the usual interpreter. -/
def swapOuter (ρ : Env Bool) : T Bool → Nat
  | .app .unpack a =>
    let x := run _ (a (0 : Fin 2)) (liftEnv Fin.elim0 ρ)
    run _ (a (1 : Fin 2)) (liftEnv
      (Fin.cases (motive := fun _ : Fin 2 => Nat) (x % 2) (fun _ => x / 2)) ρ)
  | t => run _ t ρ

def mutant (w : user_Inputs) : Starter.Word :=
  user_ones (swapOuter (user_env w) user_term)

theorem empty_agrees : mutant ([],[]) = entry_halve.execute ([],[]) := rfl
theorem eleven_agrees :
    mutant ([true,false,true],[true]) = entry_halve.execute ([true,false,true],[true]) := rfl

theorem two_six :
    entry_halve.execute ([true,true],[]) = List.replicate 6 true ∧
    mutant ([true,true],[]) = List.replicate 2 true ∧
    ¬ entry_halve.spec ([true,true],[]) (mutant ([true,true],[])) := by
  refine ⟨rfl, rfl, ?_⟩
  change List.replicate 2 true ≠ List.replicate 6 true
  decide

#print axioms installed
#print axioms empty_agrees
#print axioms eleven_agrees
#print axioms two_six
end Registers.Tests
