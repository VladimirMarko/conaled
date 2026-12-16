import Applications.Matroid.SignedComplement

/-! # Complementary minors on parallel labels, loops and empty blocks -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSignedComplement
open Applications.Matroid PluckerCoordinates SignedComplement Coefficients Equiv

abbrev Pair := Fin 1 ⊕ Fin 1
def parallel : PluckerCoordinates ℚ Pair 1 :=
  rankOne (fun _ => 1) ⟨Sum.inl 0, one_ne_zero⟩

/-- The unsigned complement would have ratio one on the two parallel labels. -/
theorem parallel_ratio :
    let a := Equiv.refl Pair
    let q := parallel.signedComplement a
    q (Function.update (a ∘ Sum.inr) 0 (a (Sum.inl 0))) / q (a ∘ Sum.inr) = -1 := by
  simpa [parallel, rankOne] using parallel.signedComplement_update (Equiv.refl Pair)
    (Equiv.refl Pair) 0 0

theorem reversed_reference (c : Fin 1 → Pair) :
    let σ := Equiv.swap (Sum.inl (0 : Fin 1)) (Sum.inr (0 : Fin 1))
    parallel.signedComplement σ c = -parallel.signedComplement (Equiv.refl Pair) c := by
  intro σ
  rw [signedComplement_change parallel σ (Equiv.refl Pair), scale_apply, Units.val_mk0]
  have h : orientation (F := ℚ) σ (Equiv.refl Pair) = -1 := by
    change InitialTract.signMap (Perm.sign σ) = -1
    rw [Perm.sign_swap Sum.inl_ne_inr, ← field_epsilon]
    exact InitialTract.evaluateMonoid_epsilon
  rw [h,neg_one_mul]

def loopLine : PluckerCoordinates ℚ Pair 1 :=
  rankOne (Sum.elim (fun _ => 1) (fun _ => 0)) ⟨Sum.inl 0,one_ne_zero⟩

theorem zero_ratio :
    let a := Equiv.refl Pair
    let q := loopLine.signedComplement a
    q (Function.update (a ∘ Sum.inr) 0 (a (Sum.inl 0))) / q (a ∘ Sum.inr) = 0 := by
  simpa [loopLine, rankOne] using loopLine.signedComplement_update (Equiv.refl Pair)
    (Equiv.refl Pair) 0 0

variable {E : Type*}

theorem empty_left {s : ℕ} (a : (Fin 0 ⊕ Fin s) ≃ E) :
    (rankZero (F := ℚ)).signedComplement a (a ∘ Sum.inr) = 1 := by
  rw [signedComplement_apply, orientation_self, one_mul]
  rfl

theorem repeated (a : (Fin 0 ⊕ Fin 2) ≃ E) (e : E) :
    (rankZero (F := ℚ)).signedComplement a (fun _ => e) = 0 :=
  PluckerCoordinates.repeated _ _ 0 1 (by decide) rfl

theorem empty_right {r : ℕ} (p : PluckerCoordinates ℚ E r) (a : (Fin r ⊕ Fin 0) ≃ E) :
    p.signedComplement a Fin.elim0 = p (a ∘ Sum.inl) := by
  rw [show (Fin.elim0 : Fin 0 → E) = a ∘ Sum.inr from Subsingleton.elim _ _,
    signedComplement_apply, orientation_self, one_mul]

end Examples.MatroidSignedComplement
