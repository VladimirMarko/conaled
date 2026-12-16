import Applications.Matroid.SignedCircuits
import Examples.MatroidConformal

/-! # Eliminating the shared label of two signed pairs -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidSignedCircuits
open Applications.Matroid FieldPlucker MatroidDecomposition MatroidConformal Function Set
open Coefficients.SignTract

def X : Fin 3 → SignType := ![1,0,-1]
def Y : Fin 3 → SignType := ![0,1,-1]

theorem signed_X : IsSignedCircuit copies X := by
  refine ⟨left,overlapping.2.2.1,?_⟩
  intro i
  fin_cases i <;> norm_num [signMap_apply,left,X]

theorem signed_Y : IsSignedCircuit copies Y := by
  refine ⟨right,overlapping.2.2.2.2.1,?_⟩
  intro i
  fin_cases i <;> norm_num [signMap_apply,right,Y]

private theorem remaining_sign {Z : Fin 3 → SignType} (hz : IsSignedCircuit copies Z)
    (h2 : Z 2 = 0) (h0 : Z 0 = X 0) : Z 1 ≠ 0 := by
  intro h1
  have he : support Z = {0} := by
    ext i
    fin_cases i <;> simp [mem_support,h0,h1,h2,X]
  have hc := circuit_size (hz.isCircuit full)
  rw [he,ncard_singleton] at hc
  contradiction

/-- X and −Y have opposite signs at 2. Retaining the positive sign
at 0 forces the negative sign at 1 by the circuit size. -/
theorem eliminate_pair : IsSignedCircuit copies ![1,-1,0] := by
  obtain ⟨Z,hz,hz2,hz0,hs⟩ := signed_X.eliminate signed_Y.neg
    (e := 2) (f := 0) (by decide) (by decide) (by decide) (by decide)
  have hn := remaining_sign hz hz2 hz0
  have hz1 : Z 1 = -1 := by
    rcases hs 1 with h | h | h
    · contradiction
    · exact (hn h).elim
    exact h
  have he : Z = ![1,-1,0] := by
    funext i
    fin_cases i <;> simp [hz0,hz1,hz2,X]
  exact he ▸ hz

/-- Eliminating 2 from X and −X leaves only the loop-free singleton
at 0 available. There is no signed circuit there. -/
theorem opposite_failure :
    IsSignedCircuit copies (-X) ∧ X 2 = -(-X) 2 ∧
      ¬ ∃ Z, IsSignedCircuit copies Z ∧ Z 2 = 0 ∧ Z 0 = X 0 ∧
        ∀ i, Z i = 0 ∨ Z i = X i ∨ Z i = (-X) i := by
  refine ⟨signed_X.neg,by decide,?_⟩
  rintro ⟨Z,hz,h2,h0,hs⟩
  have h1 : Z 1 = 0 := by simpa [X] using hs 1
  exact remaining_sign hz h2 h0 h1

end Examples.MatroidSignedCircuits
