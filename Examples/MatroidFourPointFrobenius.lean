import Applications.Matroid.FourPointDegree

/-! # All three realization degrees in small characteristic -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidFourPointFrobenius
open Applications.Matroid FourPoint

theorem collision_degree : fiberDegree (0 : ZMod 3) = 1 := by
  let x : Parameter (ZMod 3) := ⟨2,by decide,by decide⟩
  rw [fiberDegree_one,mem_range_unlabelledInvariant]
  have he := (equianharmonic_char_three x).mpr (by decide +revert)
  exact ⟨x.val,(root_iff _ _).mpr ⟨x,rfl,(equianharmonic_iff x).mp he⟩⟩

theorem no_binary (a : ZMod 2) : fiberDegree a ≠ 1 := by
  rw [ne_eq,fiberDegree_one,mem_range_unlabelledInvariant]
  rintro ⟨y,hy⟩
  obtain ⟨x,_,_⟩ := (root_iff _ _).mp hy
  exact (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) x.val |>.elim x.property.1 x.property.2

abbrev F4 := GaloisField 2 2
abbrev F8 := GaloisField 2 3

theorem four (x : Parameter F4) : invariant x = 0 := by
  let := Fintype.ofFinite F4
  have hc : Fintype.card F4 = 4 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 2 (by decide)]
    decide
  have hx := FiniteField.pow_card_sub_one_eq_one _ x.property.1
  rw [hc] at hx
  change x.val^3 = 1 at hx
  have ht : (2 : F4) = 0 := by simpa using CharP.cast_eq_zero F4 2
  apply (equianharmonic_iff x).mp
  apply (mul_eq_zero.mp (show (x.val - 1) * (x.val^2 - x.val + 1) = 0 by
    linear_combination hx + (x.val - x.val^2) * ht)).resolve_left (sub_ne_zero.mpr x.property.2)

theorem binary_zero : fiberDegree (0 : ZMod 2) = 2 := by
  have hc : 0 < Nat.card (Parameter F4) := by
    rw [card_parameter,GaloisField.card 2 2 (by decide)]
    decide
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp hc).1
  have he : invariant x = algebraMap (ZMod 2) F4 0 := by rw [four,map_zero]
  have hd := degree_dvd_ambient (ZMod 2) x
  rw [← fiberDegree_eq x he,GaloisField.finrank 2 (by decide : 2 ≠ 0)] at hd
  exact ((Nat.dvd_prime (by decide : Nat.Prime 2)).mp hd).resolve_left (no_binary _)

theorem binary_one : fiberDegree (1 : ZMod 2) = 3 := by
  have h : fiberDegree (1 : ZMod 2) ≠ 2 := by
    intro he
    have hm := (realizes_iff (1 : ZMod 2) F4).mpr (by
      rw [he,GaloisField.finrank 2 (by decide : 2 ≠ 0)])
    obtain ⟨y,hy⟩ := (mem_range_unlabelledInvariant _).mp hm
    obtain ⟨x,_,hx⟩ := (root_iff _ y).mp hy
    rw [four,map_one] at hx
    exact zero_ne_one hx
  exact ((fiberDegree_cases (1 : ZMod 2)).resolve_left (no_binary _)).resolve_left h

theorem cubic_realization : (1 : F8) ∈ Set.range unlabelledInvariant := by
  rw [← map_one (algebraMap (ZMod 2) F8),realizes_iff,binary_one,
    GaloisField.finrank 2 (by decide : 3 ≠ 0)]

/-- The full labelled class returns exactly when its single ordered
parameter returns, for every choice of basis listing. -/
theorem labelled {k K : Type*} [Field k] [Fintype k] [Field K] [Finite K] [Algebra k K]
    {P : StrongCoefficientMatroid K (Fin 4) 2} (hP : Uniform P.native)
    (L : BasisListing P.native 2) (n : ℕ) :
    let a := RescalingClasses.ofRep P rfl
    (RescalingClasses.frobenius k)^[n] a = a ↔
      (strongEquiv (strongOrbit hP)).val ^ (Fintype.card k ^ n) =
        (strongEquiv (strongOrbit hP)).val := by
  dsimp only
  rw [RescalingClasses.labelled_return k L,RescalingClasses.ratioDegree,
    ratioField_eq k hP,fix_iff,degree]

end Examples.MatroidFourPointFrobenius
