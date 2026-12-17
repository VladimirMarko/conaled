import Applications.Matroid.ModularCorrespondence
import Examples.MatroidCircuitExpansion

/-! # Signed elimination and sharp modular family sizes -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidModularElimination
open Applications.Matroid Coefficients Function Set PluckerCoordinates MatroidCircuitExpansion

theorem first : ModularElimination flatSigns 2 ∧ ¬ ModularElimination flatSigns 3 :=
  ⟨ModularElimination.of_expansion flat_signature rfl first_gap.1,
    mt (ModularElimination.expansion flat_signature rfl) first_gap.2.2⟩

theorem sharp (m : ℕ) (hm : 3 ≤ m) :
    ∃ (F E : Type) (_ : CommGroupWithZero F) (_ : NullRelation F) (_ : Tract F)
      (_ : Fintype E) (X : Set (E → F)), Nat.card E = 2*m ∧
      CircuitFamily X ∧ ModularElimination X m ∧ ¬ ModularElimination X (m+1) := by
  obtain ⟨F,E,g,n,t,f,M,X,hc,hg,p,h,h'⟩ := sharp_full m hm
  exact ⟨F,E,g,n,t,f,X,hc,p.family,ModularElimination.of_expansion p hg h,
    mt (ModularElimination.expansion p hg) h'⟩

/-- Cancel the common label of two signed edges, retaining both endpoints. -/
theorem signed :
    let u : Fin 3 → ℚ := ![1,-1,0]
    let v : Fin 3 → ℚ := ![0,1,-1]
    let w : Fin 3 → ℚ := ![1,0,-1]
    v 1 = Tract.epsilon * u 1 ∧ w 1 = 0 ∧
      ∀ i, NullFamily (eliminationTerms u (fun _ => v) {1} 0 w i) := by
  classical
  intro u v w
  refine ⟨by simp [u,v],rfl,?_⟩
  intro i
  unfold NullFamily
  change (Finset.univ.val.map (eliminationTerms u (fun _ => v) {1} 0 w i)).sum = 0
  rw [← Finset.sum_eq_multiset_sum,Fintype.sum_sum_type,Fin.sum_univ_three]
  fin_cases i <;> norm_num [eliminationTerms,u,v,w]

theorem rank_zero (s : ℕ) :
    let a := Equiv.refl (Fin 0 ⊕ Fin s)
    let S := ModularCircuits.weak a (WeakCoefficientMatroid.mk (rankZero (F := ℚ)) rankZero_strong.weak)
    S.Strong := by
  intro a S m
  exact ModularElimination.of_expansion (signaturePair a rankZero_strong.weak).circuits
    (rankZero.native_ground rankZero_strong.weak)
    ((WeakCircuits.strong_iff (WeakSignatures.ofCoordinates a rankZero rankZero_strong.weak)).mpr
      ((strong_iff_orthogonal _ rankZero_strong.weak).mp rankZero_strong) m)

theorem full_rank (r : ℕ) (S : ModularCircuits ℚ (Fin r ⊕ Fin 0) r) :
    S.circuits = ∅ ∧ S.Strong := by
  have he : S.circuits = ∅ := MatroidCircuitExpansion.full_rank r S.toWeak
  exact ⟨he,fun _ _ _ _ _ h _ => (he.subset h.primary).elim⟩

end Examples.MatroidModularElimination
