import Applications.Matroid.FourPointMatching

/-! # Ground relabelling acts by inverse matching substitution -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Coefficients Equiv
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

private theorem relabel_pair (p : PluckerCoordinates F (Fin 4) 2) (e : Perm (Fin 4)) (i j : Fin 4) :
    p.relabel e ![i,j] = p ![e⁻¹ i,e⁻¹ j] := by
  rw [PluckerCoordinates.relabel_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

theorem Full.relabel {p : PluckerCoordinates F (Fin 4) 2} (h : Full p) (e : Perm (Fin 4)) :
    Full (p.relabel e) := by
  intro i j hij
  rw [relabel_pair]
  exact h _ _ (e.symm.injective.ne hij)

def products (p : PluckerCoordinates F (Fin 4) 2) : Fin 3 → F :=
  ![p ![0,3] * p ![1,2], p ![0,1] * p ![2,3], Tract.epsilon * (p ![0,2] * p ![1,3])]

private theorem adjacent_products (p : PluckerCoordinates F (Fin 4) 2) (i j : Fin 3) :
    products (p.relabel (swap i.castSucc i.succ)) j =
      Tract.epsilon * products p (adjacentImage i j) := by
  have h (a : F) : Tract.epsilon * (Tract.epsilon * a) = a := by
    rw [← mul_assoc, Tract.epsilon_mul_self, one_mul]
  fin_cases i <;> fin_cases j <;>
    simp [-PluckerCoordinates.relabel_apply, products, relabel_pair, adjacentImage, reciprocal, swap_apply_def,
      reverse p 0 1, reverse p 1 2, reverse p 2 3, h, mul_assoc, mul_left_comm, mul_comm]

/-- The common factor is irrelevant after normalization, including when ε = 1. -/
theorem products_relabel (e : Perm (Fin 4)) (p : PluckerCoordinates F (Fin 4) 2) :
    ∃ u : F, u ≠ 0 ∧ ∀ i, products (p.relabel e) i = u * products p ((matchingHom e)⁻¹ i) := by
  induction e using adjacent_induction generalizing p with
  | one =>
    refine ⟨1, one_ne_zero, fun i ↦ ?_⟩
    rw [map_one, inv_one, one_mul]
    rfl
  | adj i =>
    refine ⟨Tract.epsilon, Tract.epsilon_ne_zero, fun j ↦ ?_⟩
    rw [matchingHom_adjacent, show (adjacentImage i)⁻¹ = adjacentImage i by revert i; decide]
    exact adjacent_products p i j
  | mul a b ha hb =>
    obtain ⟨u,hu,hu'⟩ := ha (p.relabel b)
    obtain ⟨v,hv,hv'⟩ := hb p
    refine ⟨u*v, mul_ne_zero hu hv, fun i ↦ ?_⟩
    change products (p.relabel (b.trans a)) i = _
    rw [PluckerCoordinates.relabel_trans, hu', hv', map_mul, mul_inv_rev, Perm.mul_apply,
      mul_assoc]

theorem uniform_weak_relabel (e : Perm (Fin 4)) {P : WeakCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) : Uniform (WeakCoefficientMatroid.relabel e P).native := by
  induction P using Quotient.inductionOn with
  | _ p =>
    exact (uniform_iff_full (p.property.relabel e)).mpr
      (((uniform_iff_full p.property).mp h).relabel e)

private def denominator (p : PluckerCoordinates F (Fin 4) 2) := p ![0,2] * p ![1,3]

private theorem denom_ne_zero {p : PluckerCoordinates F (Fin 4) 2} (h : Full p) :
    denominator p ≠ 0 := mul_ne_zero (h 0 2 (by decide)) (h 1 3 (by decide))

private theorem terms_mul {p : PluckerCoordinates F (Fin 4) 2} (hp : p.Weak)
    (h : Uniform (p.native hp)) (i : Fin 3) :
    (weakPairEquiv (weakOrbit (P := WeakCoefficientMatroid.mk p hp) h)).terms i *
      denominator p = products p i := by
  have hd := denom_ne_zero ((uniform_iff_full hp).mp h)
  let z := weakPairEquiv (weakOrbit (P := WeakCoefficientMatroid.mk p hp) h)
  have he := weakPairEquiv_apply (P := WeakCoefficientMatroid.mk p hp) h
  change (p.crossRatio 0 1 2 3, p.crossRatio 0 3 2 1) = (some z.val.1, some z.val.2) at he
  rw [second] at he
  change (PluckerCoordinates.ratio (products p 0) (denominator p),
    PluckerCoordinates.ratio (products p 1) (denominator p)) = _ at he
  simp only [PluckerCoordinates.ratio, ite_eq_right hd, Prod.mk.injEq, Option.some.injEq] at he
  fin_cases i
  · exact (div_eq_iff hd).mp he.1 |>.symm
  · exact (div_eq_iff hd).mp he.2 |>.symm
  · rfl

theorem weak_relabel (e : Perm (Fin 4)) {P : WeakCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) :
    weakPairEquiv (weakOrbit (uniform_weak_relabel e h)) =
      (weakPairEquiv (weakOrbit h)).permute (matchingHom e)⁻¹ := by
  induction P using Quotient.inductionOn with
  | _ p =>
    have hp := (uniform_iff_full p.property).mp h
    obtain ⟨u,_,hu⟩ := products_relabel e p.val
    apply NullPair.eq_permute (a := u * denominator p.val / denominator (p.val.relabel e))
    intro i
    apply mul_right_cancel₀ (denom_ne_zero (hp.relabel e))
    rw [mul_right_comm, div_mul_cancel₀ _ (denom_ne_zero (hp.relabel e))]
    refine (terms_mul (p.property.relabel e) (uniform_weak_relabel e h) i).trans ?_
    rw [hu, mul_assoc, mul_comm (denominator p.val)]
    exact congrArg (u * ·) (terms_mul p.property h _).symm

theorem uniform_strong_relabel (e : Perm (Fin 4)) {P : StrongCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) : Uniform (StrongCoefficientMatroid.relabel e P).native := by
  have hp : Uniform P.toWeak.native := by rwa [StrongCoefficientMatroid.native_toWeak]
  rw [StrongCoefficientMatroid.native_relabel]
  have he := uniform_weak_relabel e hp
  rwa [WeakCoefficientMatroid.native_relabel, StrongCoefficientMatroid.native_toWeak] at he

theorem strong_relabel (e : Perm (Fin 4)) {P : StrongCoefficientMatroid F (Fin 4) 2}
    (h : Uniform P.native) :
    strongPairEquiv (strongOrbit (uniform_strong_relabel e h)) =
      (strongPairEquiv (strongOrbit h)).permute (matchingHom e)⁻¹ := by
  induction P using Quotient.inductionOn with
  | _ p => exact weak_relabel e (P := WeakCoefficientMatroid.mk p.val p.property.weak) h

theorem map_relabel_pair (f : Hom F G) (e : Perm (Fin 4))
    {P : WeakCoefficientMatroid F (Fin 4) 2} (h : Uniform P.native) :
    weakPairEquiv (weakOrbit (P := WeakCoefficientMatroid.map f (WeakCoefficientMatroid.relabel e P))
      (by rw [WeakCoefficientMatroid.native_map]; exact uniform_weak_relabel e h)) =
      ((weakPairEquiv (weakOrbit h)).map f).permute (matchingHom e)⁻¹ := by
  rw [weakPairEquiv_map f (uniform_weak_relabel e h), weak_relabel, NullPair.map_permute]

theorem map_strong_relabel_pair (f : Hom F G) (e : Perm (Fin 4))
    {P : StrongCoefficientMatroid F (Fin 4) 2} (h : Uniform P.native) :
    strongPairEquiv (strongOrbit (P := StrongCoefficientMatroid.map f (StrongCoefficientMatroid.relabel e P))
      (by rw [StrongCoefficientMatroid.native_map]; exact uniform_strong_relabel e h)) =
      ((strongPairEquiv (strongOrbit h)).map f).permute (matchingHom e)⁻¹ := by
  rw [strongPairEquiv_map f (uniform_strong_relabel e h), strong_relabel, NullPair.map_permute]

end Applications.Matroid.FourPoint
