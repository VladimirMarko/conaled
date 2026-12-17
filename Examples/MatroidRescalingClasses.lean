import Applications.Matroid.StrongFoundation
import Applications.Matroid.FourPointTract
import Examples.MatroidUniversalIdyll
import Examples.MatroidFourPoint

/-! # Normalizing rescaling classes and specializing the four-point foundation -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidRescalingClasses
open Applications.Matroid Coefficients ExchangeNormalization PluckerBand.Realization
  MatroidRescaling MatroidCoefficients FourPoint

/-- Two distinct projective representations give the same normalized representative. -/
theorem parallel (c : Choice (line 1).native 1) :
    line 1 ≠ line 2 ∧ ∃ h : (line 2).native = (line 1).native,
      normalize (line 2) c h = normalize (line 1) c rfl := by
  have h : (line 2).native = (line 1).native := by rw [← line_changed.1]; simp
  exact ⟨line_changed.2,h,(RescalingClasses.normalize_eq_iff c).mpr ⟨labelUnits,line_changed.1⟩⟩

/-- At parameter zero the second label is a loop. Its scalar is entirely
independent of the first label's scalar. -/
theorem disconnected (c : Choice (line 0).native 1) :
    component (line 0).native 0 ≠ component (line 0).native 1 ∧
      normalize (line 0) c rfl = line 0 := by
  have h (t : Fin 2 → ℚˣ) : t • line 0 = line 0 := by
    rw [line,StrongCoefficientMatroid.smul_mk,StrongCoefficientMatroid.mk_eq_mk]
    refine ⟨t 0,?_⟩
    ext x
    simp [lineCoordinates,PluckerCoordinates.rankOne]
    generalize x 0 = i
    fin_cases i <;> simp
  refine ⟨fun he ↦ ?_,h _⟩
  have he' := (((line 0).smul_eq_iff labelUnits).mp (h _)).eq he
  have := congrArg Units.val he'
  norm_num [labelUnits] at this

/-- The rank-zero object has a unique map to every idyll, including
when the ground is empty. Compare support after mapping to Krasner. -/
theorem zero_rank {E : Type*} [Finite E] {N : _root_.Matroid E}
    (h : N.E = Set.univ) {j : Fin N.eRank.toNat → E} (hj : j ∈ bases N)
    (c : Choice N N.eRank.toNat) (hr : N.eRank.toNat = 0)
    (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F] [Band F] :
    Nonempty (Unique (Hom (StrongFoundation.Carrier h hj c) F)) := by
  let P : StrongCoefficientMatroid F E 0 :=
    StrongCoefficientMatroid.mk PluckerCoordinates.rankZero PluckerCoordinates.rankZero_strong
  let Q := StrongCoefficientMatroid.mk (KrasnerRecovery.coordinates N)
    (KrasnerRecovery.coordinates_strong N)
  have hp : P.native = N := by
    have he : StrongCoefficientMatroid.map (Krasner.support F) P = hr ▸ Q :=
      Subsingleton.elim _ _
    rw [← StrongCoefficientMatroid.native_map (Krasner.support F) P,he]
    have hn {r : ℕ} (e : N.eRank.toNat = r) :
        (e ▸ Q : StrongCoefficientMatroid Krasner E r).native = N := by
      subst r
      exact KrasnerRecovery.coordinates_native N h
    exact hn hr
  let : Unique (RescalingClasses N 0 F) :=
    ⟨⟨RescalingClasses.ofRep P hp⟩,fun _ ↦ Subsingleton.elim _ _⟩
  exact ⟨(StrongFoundation.homEquivAt h hj c hr).unique⟩

section Four
open MatroidUniversalIdyll MatroidFourPoint
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

private theorem uniform_le (P : StrongCoefficientMatroid F (Fin 4) 2)
    (Q : StrongCoefficientMatroid G (Fin 4) 2) (hQ : Uniform Q.native) {B}
    (hB : P.native.IsBase B) : Q.native.IsBase B := by
  induction P using Quotient.inductionOn with
  | _ p =>
    obtain ⟨x,rfl,hx⟩ := hB
    have hinj := p.val.injective_of_ne_zero hx
    have he : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
    exact he ▸ hQ (x 0) (x 1) (hinj.ne (by decide))

theorem uniform_iff (P : StrongCoefficientMatroid F (Fin 4) 2) :
    Uniform P.native ↔ P.native = M := by
  constructor
  · intro h
    apply _root_.Matroid.ext_isBase (P.native_ground.trans (four 2).native_ground.symm)
    exact fun _ _ ↦ ⟨uniform_le P (four 2) two_uniform,uniform_le (four 2) P h⟩
  intro he
  rw [he]
  exact two_uniform

def fourOrbits : RescalingClasses M 2 F ≃ StrongOrbits F where
  toFun := Quotient.map (fun p ↦ ⟨p.val,(uniform_iff _).mpr p.property⟩) (fun _ _ h ↦ h)
  invFun := Quotient.map (fun p ↦ ⟨p.val,(uniform_iff _).mp p.property⟩) (fun _ _ h ↦ h)
  left_inv a := Quotient.inductionOn a (fun _ ↦ rfl)
  right_inv a := Quotient.inductionOn a (fun _ ↦ rfl)

variable [Band F] [Band G] {i : Fin M.eRank.toNat → Fin 4}
  (hi : i ∈ bases M) (c : Choice M M.eRank.toNat)

/-- Classifying maps to any idyll are exactly the two nonzero ordered
cross ratios satisfying one ternary null relation. -/
def fourEquiv : Hom (StrongFoundation.Carrier (four 2).native_ground hi c) F ≃ NullPair F :=
  (StrongFoundation.homEquivAt (four 2).native_ground hi c rank).trans
    (fourOrbits.trans strongPairEquiv)

theorem four_natural (f : Hom (StrongFoundation.Carrier (four 2).native_ground hi c) F)
    (g : Hom F G) : fourEquiv hi c (g.comp f) = NullPair.map g (fourEquiv hi c f) := by
  have h (a : RescalingClasses M 2 F) :
      strongPairEquiv (fourOrbits (RescalingClasses.map g a)) =
        NullPair.map g (strongPairEquiv (fourOrbits a)) := by
    induction a using Quotient.inductionOn with
    | _ p => exact strongPairEquiv_map g ((uniform_iff p.val).mpr p.property)
  simp only [fourEquiv,Equiv.trans_apply,StrongFoundation.homEquivAt_natural,h]

end Four
end Examples.MatroidRescalingClasses
