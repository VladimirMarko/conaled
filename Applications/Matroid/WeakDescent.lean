import Applications.Matroid.OrbitDescent

/-! # Descent over tracts, separating the role of the long relations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients ExchangeNormalization
variable {E F G : Type*} [Finite E] {M : _root_.Matroid E} {r : ℕ}
  [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]
  (L : BasisListing M r) (i : Hom F G)

attribute [local instance] LongNull.bandOfTract LongNull.tractOfTract

namespace WeakRescalingClasses

/-- All sums longer than three are automatic after enlargement. -/
theorem mem_range_iff_ratios (hi : Function.Injective i)
    (hr : ∀ s : Multiset F, nonzeroCount s ≤ 3 → IsNull (s.map i) → IsNull s)
    (a : WeakRescalingClasses M r G) :
    a ∈ Set.range (map i) ↔ ∀ Q : BasisQuadrangle M, Q.Nondegenerate →
      crossRatio L a Q ∈ i.onUnits.range := by
  let j := LongNull.push i.toMonoidWithZeroHom (fun _ h _ ↦ i.map_null h)
  have hj : ∀ s : Multiset (LongNull F), IsNull (s.map j) → IsNull s := by
    intro s h
    change LongNull.enlarged (F := G) (Multiset.map i (show Multiset F from s)) at h
    change LongNull.enlarged (F := F) s
    rcases h with h|h
    · rcases le_or_gt (nonzeroCount s) 3 with hs|hs
      · exact Or.inl (hr s hs h)
      exact Or.inr hs
    exact Or.inr (h.trans_eq (nonzeroCount_map i.toMonoidWithZeroHom i.map_eq_zero_iff _))
  exact RescalingClasses.mem_range_iff_ratios L j hi hj a

end WeakRescalingClasses

namespace RescalingClasses

include L in
/-- Once a weak lift has been found, any representative of it tests
the remaining strong descent obstruction. -/
theorem mem_range_iff_long (hi : Function.Injective i) (a : RescalingClasses M r G)
    (P : WeakCoefficientMatroid F E r) (hp : P.native = M)
    (h : WeakRescalingClasses.map i (WeakRescalingClasses.ofRep P hp) = a.toWeak) :
    a ∈ Set.range (map i) ↔ P.Long := by
  rw [← mem_range_toWeak P hp]
  constructor
  · rintro ⟨b,rfl⟩
    exact ⟨b,WeakRescalingClasses.map_injective L i hi ((toWeak_map i b).symm.trans h.symm)⟩
  rintro ⟨b,hb⟩
  exact ⟨b,toWeak_injective ((toWeak_map i b).trans (by rw [hb,h]))⟩


end RescalingClasses

namespace WeakCoefficientMatroid

omit [Finite E] in
/-- Only sums arising in the strong relations have to be reflected. -/
theorem long_of_map (hr : ∀ s : Multiset F, s.card = r + 1 → IsNull (s.map i) → IsNull s)
    (P : WeakCoefficientMatroid F E r) (h : (map i P).Long) : P.Long := by
  induction P using Quotient.inductionOn with
  | _ p =>
    change (mk (p.val.map i) (p.property.map i)).Long at h
    rw [long_mk] at h
    apply (long_mk p.val p.property).mpr
    cases r with
    | zero => trivial
    | succ n =>
      intro x y
      apply hr _ (by simp)
      rw [Multiset.map_map,← show (p.val.map i).relationTerms x y =
        i ∘ p.val.relationTerms x y from funext (p.val.relationTerms_map _ x y)]
      exact h x y

end WeakCoefficientMatroid

namespace RescalingClasses

/-- Strong descent for arbitrary tracts. Short sums suffice to find a
weak lift. Reflection at the length of the rank-specific Plücker sums
upgrades it to a strong lift. -/
theorem tract_mem_range_iff_ratios (hi : Function.Injective i)
    (hs : ∀ s : Multiset F, nonzeroCount s ≤ 3 → IsNull (s.map i) → IsNull s)
    (hr : ∀ s : Multiset F, s.card = r + 1 → IsNull (s.map i) → IsNull s)
    (a : RescalingClasses M r G) :
    a ∈ Set.range (map i) ↔ ∀ Q : BasisQuadrangle M, Q.Nondegenerate →
      crossRatio L a Q ∈ i.onUnits.range := by
  refine ⟨fun h Q _ ↦ ratios_mem_range L i h Q,?_⟩
  intro h
  have hw : a.toWeak ∈ Set.range (WeakRescalingClasses.map i) := by
    apply (WeakRescalingClasses.mem_range_iff_ratios L i hi hs _).mpr
    intro Q hQ
    rw [WeakRescalingClasses.crossRatio,holonomy_toWeak]
    exact h Q hQ
  obtain ⟨b,hb⟩ := hw
  obtain ⟨P,hp,rfl⟩ := WeakRescalingClasses.exists_rep b
  rw [mem_range_iff_long L i hi a P hp hb]
  apply WeakCoefficientMatroid.long_of_map i hr
  rw [WeakRescalingClasses.map_ofRep] at hb
  exact (mem_range_toWeak _ ((WeakCoefficientMatroid.native_map i P).trans hp)).mp ⟨a,hb.symm⟩

end RescalingClasses
end Applications.Matroid
