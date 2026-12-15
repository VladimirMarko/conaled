import Applications.Matroid.FourPointRelabel

/-! # Four-point equivalence under ground permutations and label rescaling -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint
open Coefficients Equiv
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

/-- The six substitutions, allowing stabilizers. -/
def substitutionRel (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F] :
    Setoid (NullPair F) where
  r z w := ∃ σ, z.permute σ = w
  iseqv := {
    refl z := ⟨1, z.permute_one⟩
    symm := by
      rintro z _ ⟨σ,rfl⟩
      exact ⟨σ⁻¹, by simp [NullPair.permute_mul]⟩
    trans := by
      rintro z _ _ ⟨σ,rfl⟩ ⟨τ,rfl⟩
      exact ⟨σ*τ, (z.permute_mul σ τ).symm⟩ }

abbrev Unlabelled (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F] :=
  Quotient (substitutionRel F)

private theorem exists_relabel {z w : NullPair F} :
    (∃ e : Perm (Fin 4), z.permute (matchingHom e)⁻¹ = w) ↔ substitutionRel F z w := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨_,h⟩
  · rintro ⟨σ,h⟩
    obtain ⟨e,he⟩ := matchingHom_surjective σ⁻¹
    exact ⟨e, by rwa [he, inv_inv]⟩

theorem weak_unlabelled {P Q : WeakCoefficientMatroid F (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ e : Perm (Fin 4), ∃ t : Fin 4 → Fˣ, t • WeakCoefficientMatroid.relabel e P = Q) ↔
      (Quotient.mk (substitutionRel F) (weakPairEquiv (weakOrbit hP)) =
        Quotient.mk _ (weakPairEquiv (weakOrbit hQ))) := by
  rw [Quotient.eq, ← exists_relabel]
  apply exists_congr
  intro e
  rw [← weak_relabel e hP, weak_iff (uniform_weak_relabel e hP) hQ,
    ← NullPair.observe_injective.eq_iff, ← weakPairEquiv_apply, ← weakPairEquiv_apply,
    Prod.mk.injEq]

theorem strong_unlabelled {P Q : StrongCoefficientMatroid F (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ e : Perm (Fin 4), ∃ t : Fin 4 → Fˣ, t • StrongCoefficientMatroid.relabel e P = Q) ↔
      (Quotient.mk (substitutionRel F) (strongPairEquiv (strongOrbit hP)) =
        Quotient.mk _ (strongPairEquiv (strongOrbit hQ))) := by
  rw [Quotient.eq, ← exists_relabel]
  apply exists_congr
  intro e
  rw [← strong_relabel e hP, strong_iff (uniform_strong_relabel e hP) hQ,
    ← NullPair.observe_injective.eq_iff, ← strongPairEquiv_apply, ← strongPairEquiv_apply,
    Prod.mk.injEq]

/-- Quotient the labelled orbit space once more by the ground action. -/
def groundRel {O : Type*} (read : O ≃ NullPair F) : Setoid O where
  r x y := ∃ e : Perm (Fin 4), (read x).permute (matchingHom e)⁻¹ = read y
  iseqv := by
    simp only [exists_relabel]
    exact (Setoid.comap read (substitutionRel F)).iseqv

def unlabelledEquiv {O : Type*} (read : O ≃ NullPair F) :
    Quotient (groundRel read) ≃ Unlabelled F :=
  Quotient.congr read fun _ _ ↦ exists_relabel

def weakUnlabelledEquiv : Quotient (groundRel (weakPairEquiv (F := F))) ≃ Unlabelled F :=
  unlabelledEquiv weakPairEquiv

def strongUnlabelledEquiv : Quotient (groundRel (strongPairEquiv (F := F))) ≃ Unlabelled F :=
  unlabelledEquiv strongPairEquiv

theorem weak_ground_iff {P Q : WeakCoefficientMatroid F (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    groundRel weakPairEquiv (weakOrbit hP) (weakOrbit hQ) ↔
      ∃ e : Perm (Fin 4), ∃ t : Fin 4 → Fˣ, t • WeakCoefficientMatroid.relabel e P = Q := by
  rw [weak_unlabelled hP hQ, Quotient.eq]
  exact exists_relabel

theorem strong_ground_iff {P Q : StrongCoefficientMatroid F (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    groundRel strongPairEquiv (strongOrbit hP) (strongOrbit hQ) ↔
      ∃ e : Perm (Fin 4), ∃ t : Fin 4 → Fˣ, t • StrongCoefficientMatroid.relabel e P = Q := by
  rw [strong_unlabelled hP hQ, Quotient.eq]
  exact exists_relabel

variable {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]

/-- Coefficient change descends through the unlabelled classification. -/
def mapUnlabelled (f : Hom F G) : Unlabelled F → Unlabelled G :=
  Quotient.map (NullPair.map f) (by
    rintro z _ ⟨σ,rfl⟩
    exact ⟨σ, (NullPair.map_permute f z σ).symm⟩)

theorem mapUnlabelled_strong (f : Hom F G) (o : StrongOrbits F) :
    mapUnlabelled f (strongUnlabelledEquiv (Quotient.mk _ o)) =
      strongUnlabelledEquiv (Quotient.mk _ (mapStrong f o)) := by
  change Quotient.mk _ (NullPair.map f (strongPairEquiv o)) =
    Quotient.mk (substitutionRel G) (strongPairEquiv (mapStrong f o))
  rw [mapStrong, Equiv.apply_symm_apply]

theorem mapUnlabelled_weak (f : Hom F G) (o : WeakOrbits F) :
    mapUnlabelled f (weakUnlabelledEquiv (Quotient.mk _ o)) =
      weakUnlabelledEquiv (Quotient.mk _ (mapWeak f o)) := by
  change Quotient.mk _ (NullPair.map f (weakPairEquiv o)) =
    Quotient.mk (substitutionRel G) (weakPairEquiv (mapWeak f o))
  simp only [mapWeak, forget, mapStrong, Equiv.symm_trans_apply, Equiv.trans_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]

theorem universal_stabilizer (e : Perm (Fin 4)) :
    (∃ t : Fin 4 → Universal.Carrierˣ,
      t • StrongCoefficientMatroid.relabel e Universal.generators.realize.val =
        Universal.generators.realize.val) ↔ e ∈ matchingHom.ker := by
  have h := Universal.generators.realize.property
  rw [strong_iff (uniform_strong_relabel e h) h, ← Prod.mk.injEq,
    strongPairEquiv_apply (uniform_strong_relabel e h), strongPairEquiv_apply h,
    NullPair.observe_injective.eq_iff, strong_relabel]
  change (strongPairEquiv Universal.point).permute (matchingHom e)⁻¹ =
    strongPairEquiv Universal.point ↔ _
  rw [Universal.point_ratios, MonoidHom.mem_ker]
  change Universal.permutationEquiv (matchingHom e)⁻¹ = Universal.generators ↔ _
  have h1 : Universal.permutationEquiv 1 = Universal.generators := NullPair.permute_one _
  rw [← h1, Universal.permutationEquiv.injective.eq_iff, inv_eq_one]

variable {K : Type*} [Field K]

/-- The field parameter under the actual relabelling of a strong projective object. -/
theorem strongEquiv_relabel (e : Perm (Fin 4)) {P : StrongCoefficientMatroid K (Fin 4) 2}
    (h : Uniform P.native) :
    strongEquiv (strongOrbit (uniform_strong_relabel e h)) =
      transform (matchingHom e)⁻¹ (strongEquiv (strongOrbit h)) := by
  have he : strongOrbit (uniform_strong_relabel e h) =
      Universal.onStrong (matchingHom e)⁻¹ (strongOrbit h) :=
    strongPairEquiv.injective ((strong_relabel e h).trans (Universal.onStrong_apply _ _).symm)
  rw [he, transform, Equiv.permCongr_apply, Equiv.symm_apply_apply]

theorem field_unlabelled {P Q : StrongCoefficientMatroid K (Fin 4) 2}
    (hP : Uniform P.native) (hQ : Uniform Q.native) :
    (∃ e : Perm (Fin 4), ∃ t : Fin 4 → Kˣ, t • StrongCoefficientMatroid.relabel e P = Q) ↔
      let x := (strongEquiv (strongOrbit hP)).val
      (strongEquiv (strongOrbit hQ)).val ∈
        ({x, 1 - x, x⁻¹, (1 - x)⁻¹, (x - 1) / x, x / (x - 1)} : Set K) := by
  dsimp only
  rw [← transform_range]
  have he (e : Perm (Fin 4)) :
      (∃ t : Fin 4 → Kˣ, t • StrongCoefficientMatroid.relabel e P = Q) ↔
        (transform (matchingHom e)⁻¹ (strongEquiv (strongOrbit hP))).val =
          (strongEquiv (strongOrbit hQ)).val := by
    rw [strong_field_iff (uniform_strong_relabel e hP) hQ,
      strongEquiv_apply (uniform_strong_relabel e hP), strongEquiv_apply hQ,
      Option.some.injEq, strongEquiv_relabel]
  simp_rw [he]
  constructor
  · rintro ⟨e,h⟩
    exact ⟨_,h⟩
  · rintro ⟨σ,h⟩
    obtain ⟨e,he'⟩ := matchingHom_surjective σ⁻¹
    exact ⟨e, by rwa [he', inv_inv]⟩

end Applications.Matroid.FourPoint
