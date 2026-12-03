import Applications.Matroid.PluckerHomogeneous

/-! # Degree-zero localizations of the homogeneous Plücker band

The full localization retains a Laurent unit. The normalized chart is its
independently graded degree-zero subband.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerHomogeneous
open Coefficients Coefficients.Band PluckerCharts
universe u v

abbrev Localized (j : Coordinate) := BandLocalization.Carrier (Submonoid.powers (coordinate j))
def localization (j : Coordinate) : Hom Algebra (Localized j) := BandLocalization.unit _
def localCoordinate (j i : Coordinate) : Localized j := localization j (coordinate i)
def scale (j : Coordinate) : (Localized j)ˣ :=
  ((Localization.monoidOf (Submonoid.powers (coordinate j))).map_units
    ⟨coordinate j, Submonoid.mem_powers _⟩).unit
@[simp] theorem scale_val (j : Coordinate) : (scale j : Localized j) = localCoordinate j j :=
  IsUnit.unit_spec _

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
/-- The existing localization's universal property, specialized to homogeneous coordinates. -/
def localLift (j : Coordinate) (f : Hom Algebra B) (h : IsUnit (f (coordinate j))) :
    Hom (Localized j) B := BandLocalization.lift _ f ((isUnit_powers_iff f _).mpr h)
@[simp] theorem localLift_coordinate (j : Coordinate) (f : Hom Algebra B)
    (h : IsUnit (f (coordinate j))) (i : Coordinate) :
    localLift j f h (localCoordinate j i) = f (coordinate i) := BandLocalization.lift_of _ _ _ _

@[ext] theorem local_hom_ext {j : Coordinate} {f g : Hom (Localized j) B}
    (h : ∀ i, f (localCoordinate j i) = g (localCoordinate j i)) : f = g := by
  have he : f.comp (localization j) = g.comp (localization j) := hom_ext h
  apply Hom.ext
  have hm : f.toMonoidWithZeroHom = g.toMonoidWithZeroHom := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    exact congrArg (fun k : Hom Algebra B => k a) he
  exact DFunLike.congr_fun hm

/-- Extend the homogeneous coaction through the actual localization map. -/
def localizedCoaction (j : Coordinate) : Hom (Localized j) (LaurentBand.Carrier (Localized j)) :=
  localLift j ((LaurentBand.map (localization j)).comp coaction) (by
    have hu := ((scale j).map LaurentBand.constant.toMonoidHom).isUnit.mul
      (LaurentBand.variableUnit (A := Localized j)).isUnit
    simp only [Hom.comp_apply, coaction_coordinate, LaurentBand.map_monomial]
    change IsUnit (LaurentBand.monomial (Localized j) (localCoordinate j j) 1)
    rw [LaurentBand.monomial_factor]
    rw [zpow_one]
    change IsUnit (LaurentBand.constant (↑(scale j) : Localized j) * ↑(LaurentBand.variableUnit (A := Localized j))) at hu
    rw [scale_val] at hu
    exact hu)
@[simp] theorem localizedCoaction_coordinate (j i : Coordinate) :
    localizedCoaction j (localCoordinate j i) = LaurentBand.monomial (Localized j) (localCoordinate j i) 1 := by
  rw [localizedCoaction, localLift_coordinate, Hom.comp_apply, coaction_coordinate,
    LaurentBand.map_monomial]
  rfl

def IsLocalizedHomogeneous (j : Coordinate) (n : ℤ) (x : Localized j) : Prop :=
  localizedCoaction j x = LaurentBand.monomial (Localized j) x n
@[simp] theorem localized_homogeneous_zero (j : Coordinate) (n : ℤ) : IsLocalizedHomogeneous j n 0 := by
  simp [IsLocalizedHomogeneous]
@[simp] theorem localized_homogeneous_one (j : Coordinate) : IsLocalizedHomogeneous j 0 1 := by
  simp [IsLocalizedHomogeneous]
theorem localized_homogeneous_mul {j : Coordinate} {n m : ℤ} {x y : Localized j}
    (hx : IsLocalizedHomogeneous j n x) (hy : IsLocalizedHomogeneous j m y) :
    IsLocalizedHomogeneous j (n+m) (x*y) := by
  change localizedCoaction j (x*y) = _
  rw [Hom.map_mul, hx, hy, LaurentBand.monomial_mul]
theorem localized_homogeneous_disjoint {j : Coordinate} {n m : ℤ} {x : Localized j}
    (hn : IsLocalizedHomogeneous j n x) (hm : IsLocalizedHomogeneous j m x) (hne : n ≠ m) : x = 0 :=
  ((LaurentBand.monomial_eq_iff (Localized j) x x n m).mp (hn.symm.trans hm)).2.resolve_right hne

/-- Normalized ratios satisfy the original chart relation by unit scaling. -/
def normalizedPoint (j : Coordinate) : Chart j (Localized j) :=
  ⟨fun i => localCoordinate j i * (↑(scale j)⁻¹ : Localized j), by
    constructor
    · change localCoordinate j j * ↑(scale j)⁻¹ = 1
      rw [← scale_val, Units.mul_inv]
    · rw [quadric_scale]
      apply Band.scale
      have h := (localization j).map_null coordinate_quadric
      change IsNull ((quadric coordinate).map (localization j)) at h
      rw [quadric_map] at h
      exact h⟩
def fromChart (j : Coordinate) : Hom (PluckerCharts.Algebra j) (Localized j) :=
  (PluckerCharts.homEquiv j).symm (normalizedPoint j)
@[simp] theorem fromChart_coordinate (j i : Coordinate) :
    fromChart j (PluckerCharts.coordinate j i) = localCoordinate j i * (↑(scale j)⁻¹ : Localized j) :=
  PluckerCharts.homEquiv_symm_coordinate _ _ _

/-- The forward map retains the selected homogeneous coordinate as the Laurent variable. -/
def toLaurent (j : Coordinate) : Hom (Localized j) (LaurentBand.Carrier (PluckerCharts.Algebra j)) :=
  localLift j (homEquiv.symm ⟨fun i => LaurentBand.monomial _ (PluckerCharts.coordinate j i) 1, by
    rw [quadric_monomial]
    exact LaurentBand.null_monomial _ (PluckerCharts.coordinate_quadric j) _⟩) (by
      rw [homEquiv_symm_coordinate]
      change IsUnit (LaurentBand.monomial _ (PluckerCharts.coordinate j j) 1)
      rw [PluckerCharts.coordinate_self]
      exact (LaurentBand.variableUnit (A := PluckerCharts.Algebra j)).isUnit)
@[simp] theorem toLaurent_coordinate (j i : Coordinate) :
    toLaurent j (localCoordinate j i) = LaurentBand.monomial _ (PluckerCharts.coordinate j i) 1 := by
  rw [toLaurent, localLift_coordinate, homEquiv_symm_coordinate]

def fromLaurent (j : Coordinate) : Hom (LaurentBand.Carrier (PluckerCharts.Algebra j)) (Localized j) :=
  LaurentBand.evaluate (fromChart j) (scale j)
@[simp] theorem fromLaurent_monomial (j : Coordinate) (a : PluckerCharts.Algebra j) (n : ℤ) :
    fromLaurent j (LaurentBand.monomial _ a n) = fromChart j a * ↑(scale j ^ n) := rfl

theorem from_to_laurent (j : Coordinate) : (fromLaurent j).comp (toLaurent j) = Hom.id (Localized j) := by
  apply local_hom_ext
  intro i
  change fromLaurent j (toLaurent j (localCoordinate j i)) = localCoordinate j i
  rw [toLaurent_coordinate, fromLaurent_monomial, fromChart_coordinate, zpow_one]
  rw [mul_assoc, Units.inv_mul, mul_one]

@[simp] theorem toLaurent_scale (j : Coordinate) :
    Units.map (toLaurent j).toMonoidHom (scale j) = LaurentBand.variableUnit := by
  apply Units.ext
  change toLaurent j (scale j) = (LaurentBand.variableUnit (A := PluckerCharts.Algebra j) : LaurentBand.Carrier _)
  rw [scale_val, toLaurent_coordinate, PluckerCharts.coordinate_self]
  rfl

theorem toLaurent_fromChart (j : Coordinate) (a : PluckerCharts.Algebra j) :
    toLaurent j (fromChart j a) = LaurentBand.constant a := by
  have he : (toLaurent j).comp (fromChart j) = LaurentBand.constant := by
    apply (PluckerCharts.homEquiv j).injective
    apply Subtype.ext
    funext i
    simp only [PluckerCharts.homEquiv_apply, Hom.comp_apply, fromChart_coordinate, Hom.map_mul,
      toLaurent_coordinate, LaurentBand.constant_apply]
    have hi : toLaurent j (↑(scale j)⁻¹ : Localized j) = ↑((LaurentBand.variableUnit (A := PluckerCharts.Algebra j))⁻¹) := by
      exact congrArg (fun u : (LaurentBand.Carrier (PluckerCharts.Algebra j))ˣ => (↑u⁻¹ : LaurentBand.Carrier (PluckerCharts.Algebra j)))
        (toLaurent_scale j)
    rw [hi]
    change LaurentBand.monomial _ _ 1 * LaurentBand.monomial _ 1 (-1) = _
    rw [LaurentBand.monomial_mul]
    simp
  exact congrArg (fun f : Hom (PluckerCharts.Algebra j) (LaurentBand.Carrier (PluckerCharts.Algebra j)) => f a) he

theorem to_from_laurent (j : Coordinate) : (toLaurent j).comp (fromLaurent j) = Hom.id _ := by
  apply LaurentBand.hom_ext
  · intro a
    change toLaurent j (fromLaurent j (LaurentBand.constant a)) = LaurentBand.constant a
    rw [fromLaurent, LaurentBand.evaluate_constant, toLaurent_fromChart]
  · change toLaurent j (fromLaurent j (LaurentBand.variableUnit (A := PluckerCharts.Algebra j))) = (LaurentBand.variableUnit (A := PluckerCharts.Algebra j) : LaurentBand.Carrier (PluckerCharts.Algebra j))
    rw [fromLaurent, LaurentBand.evaluate_variable]
    exact congrArg Units.val (toLaurent_scale j)

/-- Full localization is the normalized chart together with an invertible scale. -/
def laurentEquiv (j : Coordinate) : Localized j ≃* LaurentBand.Carrier (PluckerCharts.Algebra j) where
  toFun := toLaurent j
  invFun := fromLaurent j
  left_inv x := congrArg (fun f : Hom (Localized j) (Localized j) => f x) (from_to_laurent j)
  right_inv x := congrArg (fun f : Hom (LaurentBand.Carrier (PluckerCharts.Algebra j))
    (LaurentBand.Carrier (PluckerCharts.Algebra j)) => f x) (to_from_laurent j)
  map_mul' := (toLaurent j).map_mul

private def gradedFromLaurent (j : Coordinate) :
    Hom (LaurentBand.Carrier (PluckerCharts.Algebra j)) (LaurentBand.Carrier (Localized j)) :=
  LaurentBand.evaluate (LaurentBand.constant.comp (fromChart j))
    (Units.map LaurentBand.constant.toMonoidHom (scale j) * LaurentBand.variableUnit)

private theorem gradedFromLaurent_monomial (j : Coordinate) (a : PluckerCharts.Algebra j) (n : ℤ) :
    gradedFromLaurent j (LaurentBand.monomial _ a n) =
      LaurentBand.monomial _ (fromLaurent j (LaurentBand.monomial _ a n)) n := by
  rw [gradedFromLaurent, LaurentBand.evaluate_monomial, Hom.comp_apply, fromLaurent_monomial]
  rw [mul_zpow, Units.val_mul, ← map_zpow, Units.coe_map, LaurentBand.variableUnit_zpow]
  change LaurentBand.monomial _ (fromChart j a) 0 *
    (LaurentBand.monomial _ (↑(scale j ^ n) : Localized j) 0 * LaurentBand.monomial _ 1 n) = _
  rw [LaurentBand.monomial_mul, LaurentBand.monomial_mul]
  simp

private theorem coaction_comparison (j : Coordinate) :
    (gradedFromLaurent j).comp (toLaurent j) = localizedCoaction j := by
  apply local_hom_ext
  intro i
  change gradedFromLaurent j (toLaurent j (localCoordinate j i)) = _
  rw [toLaurent_coordinate, gradedFromLaurent_monomial, localizedCoaction_coordinate]
  congr 1
  rw [fromLaurent_monomial, fromChart_coordinate, zpow_one, mul_assoc, Units.inv_mul, mul_one]

/-- The comparison preserves the independently constructed grading. -/
theorem fromLaurent_homogeneous (j : Coordinate) (a : PluckerCharts.Algebra j) (n : ℤ) :
    IsLocalizedHomogeneous j n (fromLaurent j (LaurentBand.monomial _ a n)) := by
  change localizedCoaction j _ = _
  rw [← coaction_comparison]
  change gradedFromLaurent j (toLaurent j (fromLaurent j (LaurentBand.monomial _ a n))) = _
  have hi := congrArg (fun f : Hom (LaurentBand.Carrier (PluckerCharts.Algebra j))
    (LaurentBand.Carrier (PluckerCharts.Algebra j)) => f (LaurentBand.monomial _ a n)) (to_from_laurent j)
  change toLaurent j (fromLaurent j (LaurentBand.monomial _ a n)) = LaurentBand.monomial _ a n at hi
  rw [hi, gradedFromLaurent_monomial]

/-- Fractions have integer degrees; no cancellation or nonzero denominator is assumed. -/
theorem localized_homogeneous_exists (j : Coordinate) (x : Localized j) :
    ∃ n : ℤ, IsLocalizedHomogeneous j n x := by
  obtain ⟨a,n,h⟩ := LaurentBand.exists_monomial _ (toLaurent j x)
  have hx : x = fromLaurent j (LaurentBand.monomial _ a n) := by
    rw [← h]
    exact (laurentEquiv j).left_inv x |>.symm
  rw [hx]
  exact ⟨n, fromLaurent_homogeneous j a n⟩

theorem localized_counit (j : Coordinate) (x : Localized j) :
    LaurentBand.evaluate (Hom.id (Localized j)) 1 (localizedCoaction j x) = x := by
  have h : (LaurentBand.evaluate (Hom.id (Localized j)) 1).comp (localizedCoaction j) = Hom.id _ := by
    apply local_hom_ext
    intro i
    simp
  exact congrArg (fun f : Hom (Localized j) (Localized j) => f x) h

/-- Localized nullity is exactly componentwise nullity in this integer grading. -/
theorem localized_null_components_iff (j : Coordinate) (s : Multiset (Localized j)) :
    IsNull s ↔ ∀ n : ℤ, IsNull (s.map (fun x => LaurentBand.coeff _ n (localizedCoaction j x))) := by
  constructor
  · intro hs n
    have h := (localizedCoaction j).map_null hs n
    change IsNull ((s.map (localizedCoaction j)).map (LaurentBand.coeff _ n)) at h
    rw [Multiset.map_map] at h
    exact h
  · intro h
    have hs : IsNull (s.map (localizedCoaction j)) := by
      intro n
      simpa only [Multiset.map_map, Function.comp_def] using h n
    have he := (LaurentBand.evaluate (Hom.id (Localized j)) 1).map_null hs
    change IsNull ((s.map (localizedCoaction j)).map (LaurentBand.evaluate (Hom.id (Localized j)) 1)) at he
    simpa only [Multiset.map_map, Function.comp_def, localized_counit, Multiset.map_id'] using he

theorem fromChart_homogeneous (j : Coordinate) (a : PluckerCharts.Algebra j) :
    IsLocalizedHomogeneous j 0 (fromChart j a) := by
  simpa only [fromLaurent_monomial, zpow_zero, Units.val_one, mul_one] using fromLaurent_homogeneous j a 0

theorem fromChart_injective (j : Coordinate) : Function.Injective (fromChart j) := by
  intro a b h
  apply LaurentBand.constant_injective
  simpa only [toLaurent_fromChart] using congrArg (toLaurent j) h

/-- The normalized chart exhausts exactly the independently defined degree-zero piece. -/
theorem homogeneous_zero_iff (j : Coordinate) (x : Localized j) :
    IsLocalizedHomogeneous j 0 x ↔ ∃ a : PluckerCharts.Algebra j, fromChart j a = x := by
  constructor
  · intro hx
    obtain ⟨a,n,hn⟩ := LaurentBand.exists_monomial _ (toLaurent j x)
    have he : fromLaurent j (LaurentBand.monomial _ a n) = x := by
      rw [← hn]
      exact (laurentEquiv j).left_inv x
    have hg : IsLocalizedHomogeneous j n x := he ▸ fromLaurent_homogeneous j a n
    by_cases h : n = 0
    · subst n
      refine ⟨a, ?_⟩
      simpa only [fromLaurent_monomial, zpow_zero, Units.val_one, mul_one] using he
    · have hz := localized_homogeneous_disjoint hg hx h
      exact ⟨0, by simp [hz]⟩
  · rintro ⟨a,rfl⟩
    exact fromChart_homogeneous j a

/-- Degree zero inherits multiplication from the actual localization. -/
def degreeZeroSubmonoid (j : Coordinate) : Submonoid (Localized j) where
  carrier := {x | IsLocalizedHomogeneous j 0 x}
  one_mem' := localized_homogeneous_one j
  mul_mem' hx hy := localized_homogeneous_mul hx hy
abbrev DegreeZero (j : Coordinate) := degreeZeroSubmonoid j
instance (j : Coordinate) : Zero (DegreeZero j) := ⟨⟨0,localized_homogeneous_zero j 0⟩⟩
instance (j : Coordinate) : CommMonoidWithZero (DegreeZero j) where
  zero_mul x := Subtype.ext (zero_mul x.val)
  mul_zero x := Subtype.ext (mul_zero x.val)
instance (j : Coordinate) : NullRelation (DegreeZero j) := ⟨fun s => IsNull (s.map Subtype.val)⟩
instance (j : Coordinate) : Band (DegreeZero j) where
  empty := by change IsNull (Multiset.map Subtype.val (0 : Multiset (DegreeZero j))); simp
  zero_cons s := by
    change IsNull ((0 ::ₘ s).map (fun x : DegreeZero j => x.val)) ↔ IsNull (s.map (fun x : DegreeZero j => x.val))
    rw [Multiset.map_cons]
    exact Coefficients.null_zero_cons _
  add {s t} hs ht := by
    change IsNull ((s+t).map (fun x : DegreeZero j => x.val))
    rw [Multiset.map_add]
    exact Band.add hs ht
  scale a s hs := by
    change IsNull ((s.map (a * ·)).map (fun x : DegreeZero j => x.val))
    rw [Multiset.map_map]
    have h := Band.scale a.val hs
    change IsNull ((s.map (fun x : DegreeZero j => x.val)).map (a.val * ·)) at h
    rw [Multiset.map_map] at h
    exact h
  unique_partner x := by
    have hn : IsLocalizedHomogeneous j 0 (negative x.val) := by
      change localizedCoaction j (negative x.val) = _
      rw [Hom.map_bandNegative, x.property, LaurentBand.negative_monomial]
    refine ⟨⟨negative x.val,hn⟩, ?_, ?_⟩
    · change IsNull ((x ::ₘ ⟨negative x.val,hn⟩ ::ₘ 0).map (fun x : DegreeZero j => x.val))
      simpa only [Multiset.map_cons, Multiset.map_zero] using Band.null_pair x.val
    · intro y hy
      apply Subtype.ext
      apply Band.eq_negative
      change IsNull ((x ::ₘ y ::ₘ 0).map (fun x : DegreeZero j => x.val)) at hy
      simpa only [Multiset.map_cons, Multiset.map_zero] using hy

def degreeZeroInclusion (j : Coordinate) : Hom (DegreeZero j) (Localized j) where
  toFun := Subtype.val
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_null h := h

def toDegreeZero (j : Coordinate) : Hom (PluckerCharts.Algebra j) (DegreeZero j) where
  toFun a := ⟨fromChart j a,fromChart_homogeneous j a⟩
  map_zero' := Subtype.ext (Hom.map_zero _)
  map_one' := Subtype.ext (Hom.map_one _)
  map_mul' a b := Subtype.ext (Hom.map_mul _ a b)
  map_null {s} h := by
    change IsNull ((s.map (fun a => (⟨fromChart j a,fromChart_homogeneous j a⟩ : DegreeZero j))).map Subtype.val)
    rw [Multiset.map_map]
    exact (fromChart j).map_null h

def degreeZeroEquiv (j : Coordinate) : PluckerCharts.Algebra j ≃* DegreeZero j :=
  MulEquiv.ofBijective (toDegreeZero j).toMonoidHom ⟨fun _ _ h => fromChart_injective j (congrArg Subtype.val h),
    fun x => by obtain ⟨a,ha⟩ := (homogeneous_zero_iff j x.val).mp x.property; exact ⟨a,Subtype.ext ha⟩⟩

@[simp] theorem degreeZeroEquiv_coordinate (j i : Coordinate) :
    (degreeZeroEquiv j (PluckerCharts.coordinate j i)).val =
      localCoordinate j i * (↑(scale j)⁻¹ : Localized j) := fromChart_coordinate j i

theorem fromChart_null_iff (j : Coordinate) (s : Multiset (PluckerCharts.Algebra j)) :
    IsNull (s.map (fromChart j)) ↔ IsNull s := by
  constructor
  · intro hs
    have h := (toLaurent j).map_null hs
    change IsNull ((s.map (fromChart j)).map (toLaurent j)) at h
    rw [Multiset.map_map] at h
    simpa only [Function.comp_def, toLaurent_fromChart, LaurentBand.constant_apply,
      LaurentBand.null_monomial_iff] using h
  · exact (fromChart j).map_null

theorem degreeZero_null_iff (j : Coordinate) (s : Multiset (PluckerCharts.Algebra j)) :
    IsNull (s.map (degreeZeroEquiv j)) ↔ IsNull s := by
  change IsNull ((s.map (degreeZeroEquiv j)).map Subtype.val) ↔ _
  rw [Multiset.map_map]
  exact fromChart_null_iff j s

/-- The inverse of the degree-zero identification preserves the inherited null relation. -/
def fromDegreeZero (j : Coordinate) : Hom (DegreeZero j) (PluckerCharts.Algebra j) where
  toFun := (degreeZeroEquiv j).symm
  map_zero' := by
    apply (degreeZeroEquiv j).injective
    rw [MulEquiv.apply_symm_apply]
    exact (toDegreeZero j).map_zero.symm
  map_one' := map_one _
  map_mul' := map_mul _
  map_null {s} hs := by
    apply (degreeZero_null_iff j (s.map (degreeZeroEquiv j).symm)).mp
    simpa only [Multiset.map_map, Function.comp_def, MulEquiv.apply_symm_apply, Multiset.map_id'] using hs

variable {C : Type v} [CommMonoidWithZero C] [NullRelation C] [Band C]
/-- Full localization represents a normalized point and a freely chosen unit scale. -/
def localizedHomEquiv (j : Coordinate) : Hom (Localized j) B ≃ Chart j B × Bˣ :=
  ({ toFun := fun f => f.comp (fromLaurent j)
     invFun := fun f => f.comp (toLaurent j)
     left_inv := fun f => by
       apply Hom.ext
       intro x
       change f (fromLaurent j (toLaurent j x)) = f x
       exact congrArg f ((laurentEquiv j).left_inv x)
     right_inv := fun f => by
       apply Hom.ext
       intro x
       change f (toLaurent j (fromLaurent j x)) = f x
       exact congrArg f ((laurentEquiv j).right_inv x) } :
      Hom (Localized j) B ≃ Hom (LaurentBand.Carrier (PluckerCharts.Algebra j)) B).trans
    (LaurentBand.homEquiv.trans ((PluckerCharts.homEquiv j).prodCongr (Equiv.refl Bˣ)))

@[simp] theorem localizedHomEquiv_symm_coordinate (j : Coordinate) (q : Chart j B) (u : Bˣ)
    (i : Coordinate) : (localizedHomEquiv j).symm (q,u) (localCoordinate j i) = q.val i * u := by
  change LaurentBand.evaluate ((PluckerCharts.homEquiv j).symm q) u (toLaurent j (localCoordinate j i)) = _
  rw [toLaurent_coordinate, LaurentBand.evaluate_monomial, PluckerCharts.homEquiv_symm_coordinate,
    zpow_one]

theorem localizedHomEquiv_natural (j : Coordinate) (f : Hom (Localized j) B) (g : Hom B C) :
    localizedHomEquiv j (g.comp f) =
      ((localizedHomEquiv j f).1.map g, Units.map g.toMonoidHom (localizedHomEquiv j f).2) := rfl

/-- Distinct target scales give distinct localized morphisms at the same normalized point. -/
theorem scales_separate (j : Coordinate) (q : Chart j B) (u v : Bˣ) (h : u ≠ v) :
    (localizedHomEquiv j).symm (q,u) ≠ (localizedHomEquiv j).symm (q,v) := by
  intro he
  apply h
  have hv := congrArg (fun f : Hom (Localized j) B => f (localCoordinate j j)) he
  apply Units.ext
  simpa only [localizedHomEquiv_symm_coordinate, q.property.1, one_mul] using hv

@[simp] theorem fromDegreeZero_toDegreeZero (j : Coordinate) (a : PluckerCharts.Algebra j) :
    fromDegreeZero j (toDegreeZero j a) = a := (degreeZeroEquiv j).left_inv a
@[simp] theorem toDegreeZero_fromDegreeZero (j : Coordinate) (a : DegreeZero j) :
    toDegreeZero j (fromDegreeZero j a) = a := (degreeZeroEquiv j).right_inv a

/-- Localization extends the original coaction on every homogeneous coefficient. -/
theorem localizedCoaction_localization (j : Coordinate) (x : Algebra) :
    localizedCoaction j (localization j x) = LaurentBand.map (localization j) (coaction x) := by
  have he : (localizedCoaction j).comp (localization j) =
      (LaurentBand.map (localization j)).comp coaction := by
    apply hom_ext
    intro i
    change localizedCoaction j (localCoordinate j i) = _
    simp only [localizedCoaction_coordinate, Hom.comp_apply, coaction_coordinate, LaurentBand.map_monomial]
    rfl
  exact congrArg (fun f : Hom Algebra (LaurentBand.Carrier (Localized j)) => f x) he

theorem localization_homogeneous (j : Coordinate) {x : Algebra} {n : ℤ} (h : IsHomogeneous n x) :
    IsLocalizedHomogeneous j n (localization j x) := by
  change localizedCoaction j (localization j x) = _
  rw [localizedCoaction_localization, h, LaurentBand.map_monomial]

theorem inverse_scale_homogeneous (j : Coordinate) :
    IsLocalizedHomogeneous j (-1) (↑(scale j)⁻¹ : Localized j) := by
  simpa only [fromLaurent_monomial, Hom.map_one, one_mul, zpow_neg_one] using fromLaurent_homogeneous j 1 (-1)

end Applications.Matroid.PluckerHomogeneous
