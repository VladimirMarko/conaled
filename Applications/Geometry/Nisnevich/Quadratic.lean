import Applications.Geometry.Nisnevich.QuadraticAlgebra
import Applications.Geometry.Nisnevich.BaseChange
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.Polynomial.Ideal
/-! A Nisnevich quadratic cover of the affine line over Q, with its actual
complement fiber, smooth-site realization and failure of Zariski-local sections. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open AlgebraicGeometry.Nisnevich.Quadratic
namespace AlgebraicGeometry.Nisnevich.Quadratic
abbrev line := Spec (.of (Polynomial ℚ))
abbrev V := Spec (.of pair.Ring)
def leg : V ⟶ line := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) pair.Ring))
instance : Etale leg := by
  unfold leg
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  change (algebraMap (Polynomial ℚ) pair.Ring).Etale
  rw [RingHom.etale_algebraMap]
  infer_instance

def onePoint : Spec (.of ℚ) ⟶ line :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℚ)))
/-- The point x = 1 is a closed subscheme; its source is reduced. -/
instance : IsClosedImmersion onePoint :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Polynomial.evalRingHom (1 : ℚ))) (fun q ↦ ⟨C q, by simp⟩)

open scoped TensorProduct
section Fiber
local instance : Algebra (Polynomial ℚ) ℚ :=
  (Polynomial.evalRingHom (1 : ℚ)).toAlgebra

/-- The scheme fiber over x = 1, constructed from the tensor-product fiber. -/
def fiberIso : pullback onePoint leg ≅ Spec (.of ℚ) :=
  pullbackSpecIso (Polynomial ℚ) ℚ pair.Ring ≪≫
    Scheme.Spec.mapIso tensorFiberEquiv.toRingEquiv.toCommRingCatIso.symm.op

lemma fiberIso_hom : fiberIso.hom = pullback.fst onePoint leg := by
  have h : (Scheme.Spec.mapIso
      tensorFiberEquiv.toRingEquiv.toCommRingCatIso.symm.op).hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ ⊗[Polynomial ℚ] pair.Ring))) := by
    apply congrArg Spec.map
    ext q
    exact tensorFiberEquiv.symm.commutes q
  simpa only [fiberIso, Iso.trans_hom, h, onePoint, leg,
    RingHom.algebraMap_toAlgebra] using
      (pullbackSpecIso_hom_fst' (Polynomial ℚ) ℚ pair.Ring)
end Fiber

def genericPointMap : Spec (.of (RatFunc ℚ)) ⟶ line :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (RatFunc ℚ)))

lemma no_generic_lift (a : Spec (.of (RatFunc ℚ)) ⟶ V) :
    a ≫ leg ≠ genericPointMap := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective a
  intro h
  have he : CommRingCat.ofHom (algebraMap (Polynomial ℚ) pair.Ring) ≫ φ =
      CommRingCat.ofHom (algebraMap (Polynomial ℚ) (RatFunc ℚ)) := by
    apply Spec.map_injective
    simpa [Spec.map_comp, leg, genericPointMap] using h
  let ψ : pair.Ring →ₐ[Polynomial ℚ] RatFunc ℚ :=
    { φ.hom with commutes' := fun r ↦ ConcreteCategory.congr_hom he r }
  exact no_generic_map (ψ pair.X) (pair.hasMap_X.map ψ)

lemma genericPointMap_apply (p : Spec (.of (RatFunc ℚ))) :
    genericPointMap p = genericPoint line := by
  rw [genericPoint_eq_bot_of_affine]
  have hp : p = (⊥ : PrimeSpectrum (RatFunc ℚ)) := Subsingleton.elim _ _
  subst p
  apply PrimeSpectrum.ext
  change Ideal.comap (algebraMap (Polynomial ℚ) (RatFunc ℚ)) ⊥ = ⊥
  exact Ideal.comap_bot_of_injective _ (RatFunc.algebraMap_injective ℚ)

/-- The étale leg has no section over any nonempty Zariski open. -/
lemma no_open_section (W : line.Opens) (hW : Nonempty W)
    (s : W.toScheme ⟶ V) : s ≫ leg ≠ W.ι := by
  intro hs
  have hr : Set.range genericPointMap ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    rw [genericPointMap_apply]
    exact ((genericPoint_spec line).mem_open_set_iff W.isOpen).mpr
      (by simpa using hW)
  let a := IsOpenImmersion.lift W.ι genericPointMap hr
  apply no_generic_lift (a ≫ s)
  rw [Category.assoc, hs]
  exact IsOpenImmersion.lift_fac W.ι genericPointMap hr

instance : Nontrivial pair.Ring := by
  let : Algebra (Polynomial ℚ) ℚ := (Polynomial.evalRingHom (1 : ℚ)).toAlgebra
  have h : pair.HasMap (1 : ℚ) := by
    constructor <;> norm_num [AlgebraicGeometry.Nisnevich.Quadratic.pair, Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
  exact (pair.lift 1 h).toRingHom.domain_nontrivial

/-- The étale leg is not an open immersion. -/
lemma not_openImmersion : ¬ IsOpenImmersion leg := by
  intro h
  let := h
  have hr : Set.range genericPointMap ⊆ Set.range leg := by
    rintro _ ⟨p, rfl⟩
    rw [genericPointMap_apply]
    exact ((genericPoint_spec line).mem_open_set_iff (IsOpenImmersion.isOpen_range leg)).mpr
      ⟨leg (Classical.arbitrary V), trivial, ⟨Classical.arbitrary V, rfl⟩⟩
  exact no_generic_lift (IsOpenImmersion.lift leg genericPointMap hr)
    (IsOpenImmersion.lift_fac leg genericPointMap hr)

def punctured : line.Opens := PrimeSpectrum.basicOpen (X - 1)

lemma lift_at_one {K : Type} [Field K] (φ : Polynomial ℚ →+* K) (hφ : φ X = 1) :
    ∃ b : Spec (.of K) ⟶ V, b ≫ leg = Spec.map (CommRingCat.ofHom φ) := by
  let : Algebra (Polynomial ℚ) K := φ.toAlgebra
  have h2 : (2 : K) ≠ 0 := by
    intro hz
    have he : (φ.comp Polynomial.C) (2 : ℚ) = (φ.comp Polynomial.C) 0 := by simp [hz]
    have := (φ.comp Polynomial.C).injective he
    norm_num at this
  have h4 : (4 : K) ≠ 0 := by
    convert mul_ne_zero h2 h2 using 1; norm_num
  have h : pair.HasMap (1 : K) := by
    constructor
    · simp [AlgebraicGeometry.Nisnevich.Quadratic.pair, Polynomial.aeval_def,
        RingHom.algebraMap_toAlgebra, hφ]
    · norm_num [AlgebraicGeometry.Nisnevich.Quadratic.pair, Polynomial.aeval_def,
        RingHom.algebraMap_toAlgebra, h2, h4, map_ofNat]
  refine ⟨Spec.map (CommRingCat.ofHom (pair.lift 1 h).toRingHom), ?_⟩
  rw [leg, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  exact (pair.lift 1 h).commutes r

lemma lift_away_one {K : Type} [Field K] (φ : Polynomial ℚ →+* K) (hφ : φ X ≠ 1) :
    ∃ b : Spec (.of K) ⟶ punctured.toScheme,
      b ≫ punctured.ι = Spec.map (CommRingCat.ofHom φ) := by
  have hr : Set.range (Spec.map (CommRingCat.ofHom φ)) ⊆ Set.range punctured.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    change φ (X - 1) ∉ p.asIdeal
    have hp : p = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
    subst p
    simpa using sub_ne_zero.mpr hφ
  exact ⟨IsOpenImmersion.lift _ _ hr, IsOpenImmersion.lift_fac _ _ hr⟩

def members : Bool → Scheme
  | false => punctured.toScheme
  | true => V

def arrows : ∀ i, members i ⟶ line
  | false => punctured.ι
  | true => leg

lemma covering : AlgebraicGeometry.Nisnevich.IsCover members arrows := by
  rw [AlgebraicGeometry.Nisnevich.IsCover, AlgebraicGeometry.Nisnevich.family_iff,
    AlgebraicGeometry.Nisnevich.completelyDecomposed_iff_fieldLifting]
  constructor
  · intro K _ a
    obtain ⟨φ, rfl⟩ := Spec.map_surjective a
    by_cases h : φ.hom X = 1
    · obtain ⟨b, hb⟩ := lift_at_one φ.hom h
      exact ⟨true, b, hb⟩
    · obtain ⟨b, hb⟩ := lift_away_one φ.hom h
      exact ⟨false, b, hb⟩
  · intro i
    cases i <;> dsimp [arrows] <;> infer_instance

open AlgebraicGeometry.Motivic

def structureMap : line ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))
instance : Smooth structureMap := by
  unfold structureMap
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap ℚ (Polynomial ℚ)).Smooth
  rw [RingHom.smooth_algebraMap]
  exact ⟨inferInstance, inferInstance⟩
instance : IsAffine punctured.toScheme := IsAffineOpen.Spec_basicOpen (R := .of (Polynomial ℚ)) (X - 1 : Polynomial ℚ)

def target : SmoothSite (Spec (.of ℚ)) := SmoothSite.mk structureMap
instance (i : Bool) : Etale (arrows i) := by cases i <;> dsimp [arrows] <;> infer_instance
instance (i : Bool) : IsAffine (members i) := by cases i <;> dsimp [members] <;> infer_instance

def siteMembers (i : Bool) : SmoothSite (Spec (.of ℚ)) :=
  SmoothSite.mk (arrows i ≫ structureMap)
def siteArrows (i : Bool) : siteMembers i ⟶ target :=
  MorphismProperty.Over.homMk (arrows i) rfl
lemma siteCover : Presieve.ofArrows siteMembers siteArrows ∈
    SmoothSite.Nisnevich.precoverage _ target := by
  rw [SmoothSite.Nisnevich.family_iff]
  exact (AlgebraicGeometry.Nisnevich.family_iff members arrows).mp covering

lemma onePoint_range : Set.range onePoint = (punctured : Set line)ᶜ := by
  change Set.range (PrimeSpectrum.comap (Polynomial.evalRingHom (1 : ℚ))) = _
  rw [range_comap_of_surjective _ _ (fun q ↦ ⟨C q, by simp⟩),
    Polynomial.ker_evalRingHom]
  ext x
  simp [punctured, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
  change X - 1 ∈ x.asIdeal ↔ ¬ (X - 1 ∉ x.asIdeal)
  exact not_not.symm

lemma split_on_complement (x : line) (hx : x ∉ punctured) :
    ∃ y : V, leg y = x ∧ IsIso (leg.residueFieldMap y) := by
  obtain ⟨i, y, hy, hi⟩ := (AlgebraicGeometry.Nisnevich.family_iff members arrows).mp covering |>.1 x
  cases i
  · exact (hx (hy ▸ y.property)).elim
  · exact ⟨y, hy, hi⟩

end AlgebraicGeometry.Nisnevich.Quadratic
