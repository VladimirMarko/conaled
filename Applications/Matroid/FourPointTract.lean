import Applications.Matroid.FourPointField
import Applications.Matroid.PluckerChartField

/-! # Realizing the ordered ratios of four labelled points over a tract -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Coefficients PluckerCharts PluckerCharts.FieldChart

variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

/-- The ratios in orders 0123 and 0321, with the common denominator normalized to one. -/
abbrev NullPair (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F] :=
  {z : F × F // z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ IsNull (z.1 ::ₘ z.2 ::ₘ Tract.epsilon ::ₘ 0)}

namespace NullPair

def map (f : Hom F G) (z : NullPair F) : NullPair G :=
  ⟨(f z.val.1, f z.val.2), by
    refine ⟨mt (f.map_eq_zero_iff _).mp z.property.1,
      mt (f.map_eq_zero_iff _).mp z.property.2.1, ?_⟩
    rw [← f.map_epsilon]
    have h := f.map_null z.property.2.2
    simp only [Multiset.map_cons, Multiset.map_zero] at h
    exact h⟩

def observe (z : NullPair F) := (some z.val.1, some z.val.2)

theorem observe_injective : Function.Injective (observe (F := F)) := by
  intro x y h
  apply Subtype.ext
  exact Prod.ext (Option.some.inj (congrArg Prod.fst h)) (Option.some.inj (congrArg Prod.snd h))

/-- Four minors equal one. The other two are the matching products themselves. -/
def entries (z : NullPair F) : Coordinate → F
  | .p14 => z.val.1
  | .p34 => z.val.2
  | _ => 1

def coords (z : NullPair F) : PluckerCoordinates F (Fin 4) 2 :=
  alternating (entries z) .p12 rfl

theorem strong (z : NullPair F) : (coords z).Strong := by
  rw [strong_iff_relation]
  apply relation_null_of_ordered
  have he : (fun i ↦ coords z (pair i)) = entries z := funext (ordered_pair _)
  rw [he]
  simpa only [relation, ordered, entries, mul_one, one_mul, Multiset.cons_swap] using
    z.property.2.2

theorem full (z : NullPair F) : Full (coords z) := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [coords, alternating, ordered, entries, z.property.1, z.property.2.1, Tract.epsilon_ne_zero]

def realize (z : NullPair F) : {P : StrongCoefficientMatroid F (Fin 4) 2 // Uniform P.native} :=
  ⟨StrongCoefficientMatroid.mk (coords z) (strong z),
    (uniform_iff_full (strong z).weak).mpr (full z)⟩

theorem recover (z : NullPair F) :
    ((realize z).val.crossRatio 0 1 2 3, (realize z).val.crossRatio 0 3 2 1) = observe z := by
  change ((coords z).crossRatio 0 1 2 3, (coords z).crossRatio 0 3 2 1) = _
  rw [second]
  simp [PluckerCoordinates.crossRatio, PluckerCoordinates.ratio, coords, alternating, ordered, entries, observe]

end NullPair

private theorem normalize {a b d : F} (hd : d ≠ 0)
    (h : IsNull (b ::ₘ Tract.epsilon * d ::ₘ a ::ₘ 0)) :
    IsNull (a / d ::ₘ b / d ::ₘ Tract.epsilon ::ₘ 0) := by
  rw [← Tract.scale_iff (Units.mk0 d hd)]
  simpa only [Multiset.map_cons, Multiset.map_zero, Units.val_mk0, mul_div_cancel₀ _ hd,
    mul_comm, Multiset.cons_swap] using h

theorem exists_nullPair (P : WeakCoefficientMatroid F (Fin 4) 2) (h : Uniform P.native) :
    ∃ z : NullPair F, (P.crossRatio 0 1 2 3, P.crossRatio 0 3 2 1) = NullPair.observe z := by
  induction P using Quotient.inductionOn with
  | _ p =>
    have hp := (uniform_iff_full p.property).mp h
    have ha := mul_ne_zero (hp 0 3 (by decide)) (hp 1 2 (by decide))
    have hb := mul_ne_zero (hp 0 1 (by decide)) (hp 2 3 (by decide))
    have hd := mul_ne_zero (hp 0 2 (by decide)) (hp 1 3 (by decide))
    have hs : (Set.range ![(0 : Fin 4),1,3] \ Set.range ![2]).ncard = 3 := by
      rw [Set.ncard_eq_toFinset_card']
      decide
    have hn := (relationTerms_iff p.val _ _).mp (p.property.2 _ _ hs)
    change IsNull (relation (fun i => p.val (pair i)) 0 1 2 3) at hn
    simp only [relation, ordered, pair, mul_assoc] at hn
    refine ⟨⟨(_, _), div_ne_zero ha hd, div_ne_zero hb hd, normalize hd hn⟩, ?_⟩
    change (p.val.crossRatio 0 1 2 3, p.val.crossRatio 0 3 2 1) = _
    rw [second]
    simp only [PluckerCoordinates.crossRatio, PluckerCoordinates.ratio, ite_eq_right hd,
      NullPair.observe]

def weakPairEquiv : WeakOrbits F ≃ NullPair F :=
  classify NullPair.observe NullPair.observe_injective WeakCoefficientMatroid.native
    (fun P ↦ (P.crossRatio 0 1 2 3, P.crossRatio 0 3 2 1)) exists_nullPair
    (fun _ _ hp hq ↦ (weak_iff hp hq).trans (by simp only [Prod.mk.injEq]))
    (fun z ↦ ⟨(NullPair.realize z).val.toWeak, by
      rw [StrongCoefficientMatroid.native_toWeak]
      exact (NullPair.realize z).property⟩) NullPair.recover

def strongPairEquiv : StrongOrbits F ≃ NullPair F :=
  classify NullPair.observe NullPair.observe_injective StrongCoefficientMatroid.native
    (fun P ↦ (P.crossRatio 0 1 2 3, P.crossRatio 0 3 2 1))
    (fun P h ↦ exists_nullPair P.toWeak (by rwa [StrongCoefficientMatroid.native_toWeak]))
    (fun _ _ hp hq ↦ (strong_iff hp hq).trans (by simp only [Prod.mk.injEq]))
    NullPair.realize NullPair.recover

theorem weakPairEquiv_apply {P : WeakCoefficientMatroid F (Fin 4) 2} (h : Uniform P.native) :
    (P.crossRatio 0 1 2 3, P.crossRatio 0 3 2 1) = NullPair.observe (weakPairEquiv (weakOrbit h)) :=
  (exists_nullPair P h).choose_spec

theorem strongPairEquiv_apply {P : StrongCoefficientMatroid F (Fin 4) 2} (h : Uniform P.native) :
    (P.crossRatio 0 1 2 3, P.crossRatio 0 3 2 1) =
      NullPair.observe (strongPairEquiv (strongOrbit h)) :=
  (exists_nullPair P.toWeak (by rwa [StrongCoefficientMatroid.native_toWeak])).choose_spec

/-- Forgetting strong relations induces a bijection on the uniform orbits. -/
def forget : StrongOrbits F ≃ WeakOrbits F := strongPairEquiv.trans weakPairEquiv.symm

theorem forget_apply {P : StrongCoefficientMatroid F (Fin 4) 2} (h : Uniform P.native) :
    forget (strongOrbit h) = weakOrbit (P := P.toWeak)
      (by rwa [StrongCoefficientMatroid.native_toWeak]) := by
  apply weakPairEquiv.injective
  rw [forget, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem weakPairEquiv_map (f : Hom F G) {P : WeakCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) :
    weakPairEquiv (weakOrbit (P := WeakCoefficientMatroid.map f P)
      (by rwa [WeakCoefficientMatroid.native_map])) = NullPair.map f (weakPairEquiv (weakOrbit h)) := by
  apply NullPair.observe_injective
  rw [← weakPairEquiv_apply, WeakCoefficientMatroid.crossRatio_map,
    WeakCoefficientMatroid.crossRatio_map]
  exact congrArg (Prod.map (Option.map f) (Option.map f)) (weakPairEquiv_apply h)

theorem strongPairEquiv_map (f : Hom F G) {P : StrongCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) :
    strongPairEquiv (strongOrbit (P := StrongCoefficientMatroid.map f P)
      (by rwa [StrongCoefficientMatroid.native_map])) =
      NullPair.map f (strongPairEquiv (strongOrbit h)) := by
  apply NullPair.observe_injective
  rw [← strongPairEquiv_apply, StrongCoefficientMatroid.crossRatio_map,
    StrongCoefficientMatroid.crossRatio_map]
  exact congrArg (Prod.map (Option.map f) (Option.map f)) (strongPairEquiv_apply h)

variable {K : Type*} [Field K]

theorem weakPairEquiv_field (o : WeakOrbits K) :
    (weakPairEquiv o).val = ((weakEquiv o).val, 1 - (weakEquiv o).val) := by
  induction o using Quotient.inductionOn with
  | _ p =>
    obtain ⟨x, hx, hy⟩ := ratios p.property
    have he := weakPairEquiv_apply p.property
    rw [hx, hy] at he
    have e := Option.some.inj (hx.symm.trans (weakEquiv_apply p.property))
    change (weakPairEquiv (weakOrbit p.property)).val = _
    rw [show (Quotient.mk _ p : WeakOrbits K) = weakOrbit p.property from rfl, ← e]
    exact Prod.ext (Option.some.inj (congrArg Prod.fst he.symm))
      (Option.some.inj (congrArg Prod.snd he.symm))

theorem strongPairEquiv_field (o : StrongOrbits K) :
    (strongPairEquiv o).val = ((strongEquiv o).val, 1 - (strongEquiv o).val) := by
  induction o using Quotient.inductionOn with
  | _ p =>
    exact weakPairEquiv_field (weakOrbit (P := p.val.toWeak)
      (by rw [StrongCoefficientMatroid.native_toWeak]; exact p.property))

end Applications.Matroid.FourPoint
