import Applications.Matroid.UniformObstruction

/-! # The first possible failure of weak-to-strong over tracts -/

set_option autoImplicit false
set_option warningAsError true
namespace Examples.MatroidUniformObstruction
open Applications.Matroid Applications.Matroid.Coefficients CountingTract

theorem five_suffice {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
    [Finite E] {r : ℕ} (p : PluckerCoordinates F E r) (hp : p.Weak) (hc : Nat.card E ≤ 5) :
    p.Strong := hp.2.strong_of_card_le_five hc

local instance : Fact (2 ≤ 2+1) := ⟨by decide⟩

/-- The first possible rank and corank are both three. -/
theorem six_labels :
    Nat.card (Labels 2) = 6 ∧ (obstruction 2).FullSupport ∧
      (obstruction 2).Weak ∧ ¬ (obstruction 2).Strong :=
  ⟨card_labels 2,full,weak (m := 2+1) le_rfl full,not_strong⟩

theorem connected :
    ∀ B D, (obstruction 2).IsBase B → (obstruction 2).IsBase D →
      BasisPath (obstruction 2).IsBase B D :=
  ((obstruction 2).weak_iff_threeTerm_basisPath.mp six_labels.2.2.1).2

theorem four_terms :
    nonzeroCount (Finset.univ.val.map ((obstruction 2).relationTerms Sum.inl Sum.inr)) = 4 ∧
      ¬ NullFamily ((obstruction 2).relationTerms Sum.inl Sum.inr) := by
  refine ⟨?_,missing_relation⟩
  rw [(full (n := 2)).term_count Sum.inl_injective Sum.inr_injective]
  exact index_size 2

theorem krasner_recovery :
    ((obstruction 2).map (Krasner.support _)).Strong ∧
      ∀ B, ((obstruction 2).map (Krasner.support _)).IsBase B ↔ (obstruction 2).IsBase B :=
  ⟨support_strong (n := 2) le_rfl,PluckerCoordinates.map_isBase _ _⟩

/-- A bound m at any level from three on is strictly weaker than m + 1,
even among uniform weak systems on the minimum possible number of labels. -/
theorem sharp (m : ℕ) (hm : 3 ≤ m) :
    ∃ (F E : Type) (_ : CommGroupWithZero F) (_ : NullRelation F) (_ : Tract F)
      (p : PluckerCoordinates F E m), Nat.card E = 2*m ∧ p.FullSupport ∧
        p.Weak ∧ p.Bounded m ∧ ¬ p.Bounded (m+1) := by
  cases m with
  | zero => omega
  | succ n =>
    let : Fact (2 ≤ n+1) := ⟨by omega⟩
    exact ⟨Carrier (n+1),Labels n,inferInstance,inferInstance,inferInstance,
      obstruction n,card_labels n,full,weak hm full,bounded full,not_next_bound⟩

end Examples.MatroidUniformObstruction
