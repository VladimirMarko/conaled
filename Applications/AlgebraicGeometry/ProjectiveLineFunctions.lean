import Applications.AlgebraicGeometry.ProjectiveLine

/-! Global functions, distinct zero and infinity, and nonaffineness over every nonzero base. -/
noncomputable section
namespace OrdinaryProjectiveLine
open CategoryTheory Limits AlgebraicGeometry Opposite
open scoped LaurentPolynomial
universe u
variable (R : Type u) [CommRing R]

theorem zeroAffine_not_overlap (p : base R) : zeroAffine R p ∉ Set.range (overlap₀ R) := by
  rintro ⟨z, hz⟩
  have hx : Polynomial.X ∈ (zeroAffine R p : PrimeSpectrum (Polynomial R)).asIdeal := by
    change Polynomial.eval 0 Polynomial.X ∈ p.asIdeal
    simp
  rw [← hz] at hx
  change Polynomial.toLaurent Polynomial.X ∈ z.asIdeal at hx
  rw [Polynomial.toLaurent_X] at hx
  exact z.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hx (LaurentPolynomial.isUnit_T 1))

theorem zero_ne_infinity [Nontrivial R] : zero R ≠ infinity R := by
  intro h
  let p : base R := Classical.choice inferInstance
  have hp := congrArg (fun f : base R ⟶ projectiveLine R => f p) h
  change chart₀ R (zeroAffine R p) = chartInf R (zeroAffine R p) at hp
  obtain ⟨z, hz, _⟩ := (chart_eq_iff R _ _).mp hp
  exact zeroAffine_not_overlap R p ⟨z, hz⟩

theorem swap_ne_id [Nontrivial R] : swap R ≠ 𝟙 _ := by
  intro h
  apply zero_ne_infinity R
  simpa [h] using (zero_swap R)

/-- Any map to an affine scheme factors uniquely through the base structure map. -/
theorem affine_factorization (A : CommRingCat.{u}) (f : projectiveLine R ⟶ Spec A) :
    ∃! g : base R ⟶ Spec A, toBase R ≫ g = f := by
  let p := Spec.preimage (chart₀ R ≫ f)
  let q := Spec.preimage (chartInf R ≫ f)
  have hp : Spec.map p = chart₀ R ≫ f := Spec.map_preimage _
  have hq : Spec.map q = chartInf R ≫ f := Spec.map_preimage _
  have he : p ≫ CommRingCat.ofHom Polynomial.toLaurent =
      q ≫ CommRingCat.ofHom Polynomial.toLaurent ≫
        CommRingCat.ofHom (LaurentPolynomial.invert (R := R)).toRingHom := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, hp, hq, Category.assoc, overlap₀, overlapInf, inversion_hom] using
      congrArg (fun k => k ≫ f) (overlap_condition R)
  have hc (a : A) : p.hom a = Polynomial.C ((p.hom a).coeff 0) ∧
      q.hom a = Polynomial.C ((p.hom a).coeff 0) := by
    have ha := congrArg (fun k : A ⟶ CommRingCat.of R[T;T⁻¹] => k.hom a) he
    change Polynomial.toLaurent (p.hom a) = LaurentPolynomial.invert (Polynomial.toLaurent (q.hom a)) at ha
    obtain ⟨r, hpr, hqr⟩ := (overlap_iff_constants _ _).mp ha
    simpa [hpr] using And.intro hpr hqr
  let g : A ⟶ CommRingCat.of R := CommRingCat.ofHom ((Polynomial.evalRingHom 0).comp p.hom)
  have hgp : g ≫ CommRingCat.ofHom Polynomial.C = p := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change Polynomial.C (Polynomial.eval 0 (p.hom a)) = p.hom a
    rw [(hc a).1]
    simp
  have hgq : g ≫ CommRingCat.ofHom Polynomial.C = q := by
    rw [hgp]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact (hc a).1.trans (hc a).2.symm
  have hfactor : toBase R ≫ Spec.map g = f := by
    apply pushout.hom_ext
    · change chart₀ R ≫ toBase R ≫ Spec.map g = chart₀ R ≫ f
      rw [← Category.assoc, chart₀_toBase]
      change Spec.map _ ≫ Spec.map g = _
      rw [← Spec.map_comp, hgp, hp]
    · change chartInf R ≫ toBase R ≫ Spec.map g = chartInf R ≫ f
      rw [← Category.assoc, chartInf_toBase]
      change Spec.map _ ≫ Spec.map g = _
      rw [← Spec.map_comp, hgq, hq]
  refine ⟨Spec.map g, hfactor, ?_⟩
  intro g' hg'
  have hh := congrArg (fun k => zero R ≫ k) hfactor
  have hh' := congrArg (fun k => zero R ≫ k) hg'
  simpa only [← Category.assoc, zero_toBase, Category.id_comp] using hh'.trans hh.symm

theorem toSpecΓ_factor : toBase R ≫ zero R ≫ (projectiveLine R).toSpecΓ =
    (projectiveLine R).toSpecΓ := by
  obtain ⟨g, hg, _⟩ := affine_factorization R _ (projectiveLine R).toSpecΓ
  rw [← hg]
  simp only [zero_toBase_assoc]

theorem zero_infinity_appTop : (zero R).appTop = (infinity R).appTop := by
  obtain ⟨g, hg, _⟩ := affine_factorization R _ (projectiveLine R).toSpecΓ
  have he : zero R ≫ (projectiveLine R).toSpecΓ = infinity R ≫ (projectiveLine R).toSpecΓ := by
    rw [← hg]
    simp only [zero_toBase_assoc, infinity_toBase_assoc]
  have ha := congrArg Scheme.Hom.appTop he
  simpa only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, cancel_epi] using ha

theorem not_isAffine [Nontrivial R] : ¬ IsAffine (projectiveLine R) := by
  intro h
  exact zero_ne_infinity R (ext_of_isAffine (zero_infinity_appTop R))

/-- Structural global-functions comparison; its inverse is restriction along zero. -/
def globalFunctionsIso : CommRingCat.of R ≅ Γ(projectiveLine R, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm ≪≫ {
    hom := (toBase R).appTop
    inv := (zero R).appTop
    hom_inv_id := by rw [← Scheme.Hom.comp_appTop, zero_toBase, Scheme.Hom.id_appTop]
    inv_hom_id := by
      have ha := congrArg Scheme.Hom.appTop (toSpecΓ_factor R)
      simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc] at ha
      exact (cancel_epi (Scheme.ΓSpecIso Γ(projectiveLine R, ⊤)).hom).mp (by simpa using ha) }

@[simp] theorem globalFunctionsIso_hom : (globalFunctionsIso R).hom =
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (toBase R).appTop := rfl

/-- The local coordinates do not define a global affine-valued map. -/
theorem no_global_coordinates [Nontrivial R] :
    ¬ ∃ f : projectiveLine R ⟶ affineLine R, chart₀ R ≫ f = 𝟙 _ ∧ chartInf R ≫ f = 𝟙 _ := by
  rintro ⟨f, hf, hg⟩
  have he := congrArg (fun k => k ≫ f) (overlap_condition R)
  simp only [Category.assoc, hf, hg, Category.comp_id] at he
  have he' : CommRingCat.ofHom (Polynomial.toLaurent : Polynomial R →+* R[T;T⁻¹]) =
      CommRingCat.ofHom Polynomial.toLaurent ≫
        CommRingCat.ofHom (LaurentPolynomial.invert (R := R)).toRingHom := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, overlap₀, overlapInf, inversion_hom] using he
  have hx := congrArg (fun k : CommRingCat.of (Polynomial R) ⟶ CommRingCat.of R[T;T⁻¹] =>
    k.hom Polynomial.X) he'
  exact incompatible_coordinates hx
end OrdinaryProjectiveLine
