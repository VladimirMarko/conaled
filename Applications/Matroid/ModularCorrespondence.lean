import Applications.Matroid.ModularExpansion
import Applications.Matroid.CircuitCorrespondence

/-! # Projective coordinates from primitive modular elimination -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Set Function Coefficients PluckerCoordinates
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F] [Fintype E]
  {M N : _root_.Matroid E} {X : Set (E → F)} {m r s : ℕ}

namespace ModularElimination

/-- Testing pairs suffices at three. With no auxiliary the primary itself works. -/
theorem three_iff : ModularElimination X 3 ↔
    ∀ ⦃u v e z⦄, ModularFamily X u v {e} z →
      ∃ w ∈ X, w e = 0 ∧ ∀ i, NullFamily (eliminationTerms u v {e} z w i) := by
  classical
  constructor
  · intro h u v e z a
    simpa using h a (by simp)
  intro h u v S z a hm
  rcases S.eq_empty_or_nonempty with rfl|hn
  · refine ⟨u,a.primary,by simp,fun i => ?_⟩
    refine (Tract.nullFamily_pair_iff _
      (show (Sum.inr () : E ⊕ Unit) ≠ Sum.inl z by simp) ?_).mpr ?_
    · rintro (y|b) h₁ h₂
      · have hy : y ≠ z := by grind
        simp [eliminationTerms,hy]
      · cases b; contradiction
    simp [eliminationTerms]
  obtain ⟨e,rfl⟩ := ncard_eq_one.mp (show S.ncard = 1 by have := hn.ncard_pos; omega)
  simpa using h a

omit [Fintype E] [NullRelation F] [Tract F] in
theorem unique (p : IsSignature M.IsCircuit X) (q : IsSignature N.IsCircuit X)
    (hg : M.E = N.E) : M = N :=
  _root_.Matroid.ext_isCircuit hg fun C _ => (p.supports C).symm.trans (q.supports C)

/-- The ordinary support matroid exists and is forced by the primitive axioms. -/
theorem iff_unique (hm : 3 ≤ m) :
    CircuitFamily X ∧ ModularElimination X m ↔
      ∃! M : _root_.Matroid E, M.E = univ ∧ IsSignature M.IsCircuit X ∧ CircuitExpansion M X m := by
  constructor
  · rintro ⟨f,h⟩
    have p := signature f h hm
    exact ⟨_,⟨rfl,p,expansion p rfl h⟩,fun _ q => unique q.2.1 p q.1⟩
  rintro ⟨_,⟨hg,p,he⟩,_⟩
  exact ⟨p.family,of_expansion p hg he⟩

end ModularElimination

/-- The only data are the vectors. Even the rank condition refers to the
ordinary matroid constructed from modular pair elimination. -/
@[ext] structure ModularCircuits (F E : Type*) [CommGroupWithZero F] [NullRelation F]
    [Tract F] [Fintype E] (r : ℕ) where
  circuits : Set (E → F)
  family : CircuitFamily circuits
  pairs : ModularElimination circuits 3
  rank : (ModularElimination.presentation family pairs le_rfl).matroid.eRank.toNat = r

namespace ModularCircuits
open ModularElimination

def toWeak (p : ModularCircuits F E r) : WeakCircuits F E r :=
  let h := signature p.family p.pairs le_rfl
  ⟨_,p.circuits,rfl,p.rank,h,expansion h rfl p.pairs⟩

def forget : WeakCircuits F E r ≃ ModularCircuits F E r where
  toFun p :=
    let h := of_expansion p.circuit p.ground p.expansion
    ⟨p.circuits,p.circuit.family,h,by
      rw [unique (signature p.circuit.family h le_rfl) p.circuit p.ground.symm]
      exact p.rank⟩
  invFun := toWeak
  left_inv p := WeakCircuits.ext (unique (signature _ _ _) p.circuit p.ground.symm) rfl
  right_inv _ := rfl

variable (a : (Fin r ⊕ Fin s) ≃ E)

def weak : WeakCoefficientMatroid F E r ≃ ModularCircuits F E r :=
  (WeakCircuits.weak a).trans forget

@[simp] theorem weak_circuits (p : PluckerCoordinates F E r) (hp : p.Weak) :
    (weak a (WeakCoefficientMatroid.mk p hp)).circuits = p.circuitVectors a := rfl

def Strong (p : ModularCircuits F E r) : Prop := ∀ m, ModularElimination p.circuits m

def strong : StrongCoefficientMatroid F E r ≃ {p : ModularCircuits F E r // p.Strong} :=
  (WeakCircuits.strong a).trans (forget.subtypeEquiv fun p =>
    forall_congr' fun _ => (iff_expansion p.circuit p.ground).symm)

theorem strong_val (P : StrongCoefficientMatroid F E r) :
    (strong a P).val = weak a P.toWeak := rfl

end ModularCircuits
end Applications.Matroid
