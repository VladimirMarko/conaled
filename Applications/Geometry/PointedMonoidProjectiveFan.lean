import Applications.Geometry.PointedMonoidProjectiveLine
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Geometry.Convex.Cone.Face.Basic
import Mathlib.Algebra.Module.Hom

/-! # Character monoids of the standard projective fan

The character lattice is the kernel of the sum of homogeneous exponents.
On an intersection indexed by `I`, negative exponents are allowed exactly at
coordinates in `I`. These monoids do not depend on a choice of chart origin.
-/

noncomputable section
open scoped BigOperators
open PointedMonoidAlgebra
universe u v
namespace PointedMonoidProjectiveFan

variable (ι : Type u) [Fintype ι]

/-- Homogeneous exponents of total degree zero. -/
def characterLattice : AddSubgroup (ι → ℤ) where
  carrier := {m | ∑ i, m i = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simpa only [Pi.add_apply, Finset.sum_add_distrib, ha, hb] using (add_zero (0 : ℤ))
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, ha, neg_zero]

abbrev Lattice := characterLattice ι

@[simp] theorem lattice_sum (m : Lattice ι) : ∑ i, m.val i = 0 := m.property

/-- The dual monoid on the intersection where the coordinates in `I` are invertible. -/
def exponentMonoid (I : Finset ι) : AddSubmonoid (Lattice ι) where
  carrier := {m | ∀ j, j ∉ I → 0 ≤ m.val j}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb j hj
    exact add_nonneg (ha j hj) (hb j hj)

/-- The pointed coordinate monoid of a fan intersection. -/
abbrev Coordinates (I : Finset ι) := WithZero (Multiplicative (exponentMonoid ι I))

@[simp] theorem mem_exponentMonoid (I : Finset ι) (m : Lattice ι) :
    m ∈ exponentMonoid ι I ↔ ∀ j, j ∉ I → 0 ≤ m.val j := Iff.rfl

/-- Enlarging the set of inverted coordinates enlarges the exponent monoid. -/
theorem exponentMonoid_mono {I J : Finset ι} (h : I ⊆ J) :
    exponentMonoid ι I ≤ exponentMonoid ι J := by
  intro m hm j hj
  exact hm j (fun hi => hj (h hi))

/-- Restrictions of fan charts are induced by inclusion in the common lattice. -/
def inclusion {I J : Finset ι} (h : I ⊆ J) : Coordinates ι I →*₀ Coordinates ι J :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun m => ⟨m.val, exponentMonoid_mono ι h m.property⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

@[simp] theorem inclusion_refl (I : Finset ι) :
    inclusion ι (Finset.Subset.refl I) = MonoidWithZeroHom.id _ := by
  ext x
  cases x; rfl

@[simp] theorem inclusion_comp {I J K : Finset ι} (h : I ⊆ J) (k : J ⊆ K) :
    (inclusion ι k).comp (inclusion ι h) = inclusion ι (h.trans k) := by
  ext x
  cases x; rfl

variable [DecidableEq ι]

/-- The exponent of the homogeneous ratio `X_j / X_i`. -/
def ratio (i j : ι) : Lattice ι :=
  ⟨Pi.single j 1 - Pi.single i 1, by simp [characterLattice, Finset.sum_sub_distrib]⟩

@[simp] theorem ratio_apply (i j k : ι) :
    (ratio ι i j).val k = (if k = j then 1 else 0) - (if k = i then 1 else 0) := by
  simp [ratio, Pi.single_apply, eq_comm]

@[simp] theorem ratio_self (i : ι) : ratio ι i i = 0 := by
  apply Subtype.ext
  simp [ratio]

/-- A ratio is regular wherever its denominator coordinate is invertible. -/
theorem ratio_mem {I : Finset ι} {i : ι} (hi : i ∈ I) (j : ι) :
    ratio ι i j ∈ exponentMonoid ι I := by
  intro k hk
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  simp only [ratio_apply, ite_eq_right hki, sub_zero]
  split_ifs <;> norm_num

/-- Coordinate changes satisfy the cocycle equation in the common lattice. -/
theorem ratio_add (i j k : ι) : ratio ι i j + ratio ι j k = ratio ι i k := by
  apply Subtype.ext
  ext l
  simp only [AddSubgroup.coe_add, Pi.add_apply, ratio_apply]
  omega

/-- Away from one coordinate, the remaining exponents determine a character. -/
theorem lattice_ext_away (i : ι) {m n : Lattice ι}
    (h : ∀ j, j ≠ i → m.val j = n.val j) : m = n := by
  apply Subtype.ext
  funext j
  by_cases hj : j = i
  · subst j
    have hs : ∑ j, (m.val j - n.val j) = 0 := by
      rw [Finset.sum_sub_distrib, lattice_sum, lattice_sum, sub_self]
    have he : ∑ j, (m.val j - n.val j) = m.val i - n.val i := by
      apply Finset.sum_eq_single i
      · intro j _ hji
        rw [h j hji, sub_self]
      · simp
    rw [he] at hs
    exact sub_eq_zero.mp hs
  · exact h j hj

/-- Restore the omitted homogeneous exponent by enforcing total degree zero. -/
def restore (i : ι) (f : {j : ι // j ≠ i} → ℤ) : Lattice ι :=
  ∑ j, f j • ratio ι i j.val

@[simp] theorem restore_apply (i : ι) (f : {j : ι // j ≠ i} → ℤ)
    (j : {j : ι // j ≠ i}) : (restore ι i f).val j.val = f j := by
  change (∑ k, f k • ratio ι i k.val).val j.val = f j
  simp only [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply, AddSubgroup.coe_zsmul,
    Pi.smul_apply, smul_eq_mul, ratio_apply, ite_eq_right j.property, sub_zero]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    have hne : j.val ≠ k.val := fun h => hkj (Subtype.ext h.symm)
    simp [hne]
  · simp

/-- The homogeneous character lattice is free on the ratios to any chosen coordinate. -/
def latticeEquiv (i : ι) : Lattice ι ≃+ ({j : ι // j ≠ i} → ℤ) where
  toFun m j := m.val j.val
  invFun := restore ι i
  left_inv _m := lattice_ext_away ι i (fun j hj => restore_apply ι i _ ⟨j, hj⟩)
  right_inv f := funext (restore_apply ι i f)
  map_add' _ _ := rfl

/-- Integer coordinates on the inverted variables and natural coordinates elsewhere. -/
abbrev Mixed (I : Finset ι) (i : ι) :=
  ({j : ι // j ∈ I ∧ j ≠ i} → ℤ) × ({j : ι // j ∉ I} → ℕ)

private def mixedRestore (I : Finset ι) (i : ι) (hi : i ∈ I)
    (f : Mixed ι I i) : exponentMonoid ι I :=
  ⟨restore ι i (fun j => if hj : j.val ∈ I then f.1 ⟨j.val, hj, j.property⟩
      else (f.2 ⟨j.val, hj⟩ : ℤ)), by
    intro j hj
    have hji : j ≠ i := fun h => hj (h ▸ hi)
    rw [restore_apply ι i _ ⟨j, hji⟩]
    simp only [dite_eq_right hj]
    exact Int.natCast_nonneg _⟩

/-- The mixed integer/natural presentation is derived from the lattice inequalities. -/
def mixedEquiv (I : Finset ι) (i : ι) (hi : i ∈ I) :
    exponentMonoid ι I ≃+ Mixed ι I i where
  toFun m := (fun j => m.val.val j.val, fun j => (m.val.val j.val).toNat)
  invFun := mixedRestore ι I i hi
  left_inv m := by
    apply Subtype.ext
    apply lattice_ext_away ι i
    intro j hji
    change (restore ι i _).val j = m.val.val j
    rw [restore_apply ι i _ ⟨j, hji⟩]
    split_ifs with hj
    · rfl
    · exact Int.toNat_of_nonneg (m.property j hj)
  right_inv f := by
    apply Prod.ext
    · funext j
      change (restore ι i _).val j.val = f.1 j
      rw [restore_apply ι i _ ⟨j.val, j.property.2⟩]
      simp only [dite_eq_left j.property.1]
    · funext j
      have hji : j.val ≠ i := fun h => j.property (h ▸ hi)
      change ((restore ι i _).val j.val).toNat = f.2 j
      rw [restore_apply ι i _ ⟨j.val, hji⟩]
      simp only [dite_eq_right j.property, Int.toNat_natCast]
  map_add' a b := by
    apply Prod.ext
    · rfl
    · funext j
      exact Int.toNat_add (a.property j.val j.property) (b.property j.val j.property)

/-- A single denominator inverts all newly allowed negative exponents. -/
def denominatorExponent (I J : Finset ι) (i : ι) (hi : i ∈ I) :
    exponentMonoid ι I :=
  ∑ j ∈ J \ I, ⟨ratio ι i j, ratio_mem ι hi j⟩

/-- Outside the old chart indices the denominator has exponent one precisely
at the newly inverted coordinates. -/
theorem denominatorExponent_apply (I J : Finset ι) (i : ι) (hi : i ∈ I)
    (j : ι) (hj : j ∉ I) :
    (denominatorExponent ι I J i hi).val.val j = if j ∈ J then 1 else 0 := by
  have hji : j ≠ i := fun h => hj (h ▸ hi)
  simp only [denominatorExponent, AddSubmonoidClass.coe_finsetSum,
    Finset.sum_apply, ratio_apply, ite_eq_right hji, sub_zero]
  simp [Finset.mem_sdiff, hj]

/-- Every overlap exponent admits a common power denominator in an earlier chart. -/
theorem clear_denominators {I J : Finset ι} (i : ι) (hi : i ∈ I)
    (m : exponentMonoid ι J) :
    ∃ k : ℕ, m.val + k • (denominatorExponent ι I J i hi).val ∈ exponentMonoid ι I := by
  let k : ℕ := ∑ j, (-m.val.val j).toNat
  refine ⟨k, ?_⟩
  intro j hj
  change 0 ≤ m.val.val j + (k : ℤ) * (denominatorExponent ι I J i hi).val.val j
  rw [denominatorExponent_apply ι I J i hi j hj]
  by_cases hjJ : j ∈ J
  · rw [ite_eq_left hjJ, mul_one]
    have hb : (-m.val.val j).toNat ≤ k :=
      Finset.single_le_sum (f := fun l => (-m.val.val l).toNat)
        (fun l _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · rw [ite_eq_right hjJ, mul_zero, add_zero]
    exact m.property j hjJ

/-- The principal denominator for an overlap inclusion. -/
def denominator (I J : Finset ι) (i : ι) (hi : i ∈ I) : Coordinates ι I :=
  (Multiplicative.ofAdd (denominatorExponent ι I J i hi) :
    Multiplicative (exponentMonoid ι I))

omit [DecidableEq ι] in
/-- Chart inclusions are injective, including the adjoined zero. -/
theorem inclusion_injective {I J : Finset ι} (h : I ⊆ J) :
    Function.Injective (inclusion ι h) := by
  apply WithZero.map'_injective
  intro a b hab
  change a.toAdd = b.toAdd
  apply Subtype.ext
  exact congrArg (fun z : Multiplicative (exponentMonoid ι J) => z.toAdd.val) hab

/-- The chosen overlap denominator becomes a unit on the smaller open chart. -/
theorem denominator_isUnit {I J : Finset ι} (h : I ⊆ J) (i : ι) (hi : i ∈ I) :
    IsUnit (inclusion ι h (denominator ι I J i hi)) := by
  let d := denominatorExponent ι I J i hi
  let dJ : exponentMonoid ι J := ⟨d.val, exponentMonoid_mono ι h d.property⟩
  let eJ : exponentMonoid ι J := ⟨-d.val, by
    intro j hj
    have hjI : j ∉ I := fun hjI => hj (h hjI)
    change 0 ≤ -d.val.val j
    rw [denominatorExponent_apply ι I J i hi j hjI]
    simp [hj]⟩
  refine ⟨⟨(Multiplicative.ofAdd dJ : Multiplicative (exponentMonoid ι J)),
    (Multiplicative.ofAdd eJ : Multiplicative (exponentMonoid ι J)), ?_, ?_⟩, rfl⟩
  · rw [← WithZero.coe_mul, ← WithZero.coe_one]
    apply congrArg WithZero.coe
    change dJ + eJ = 0
    apply Subtype.ext
    exact add_neg_cancel d.val
  · rw [← WithZero.coe_mul, ← WithZero.coe_one]
    apply congrArg WithZero.coe
    change eJ + dJ = 0
    apply Subtype.ext
    exact neg_add_cancel d.val

/-- The overlap inclusion satisfies the native localization universal property. -/
def localizationMap {I J : Finset ι} (h : I ⊆ J) (i : ι) (hi : i ∈ I) :
    Submonoid.LocalizationMap (Submonoid.powers (denominator ι I J i hi))
      (Coordinates ι J) where
  toFun := inclusion ι h
  map_mul' := map_mul (inclusion ι h)
  isLocalizationMap :=
    { map_units := by
        rintro ⟨_, k, rfl⟩
        rw [map_pow]
        exact (denominator_isUnit ι h i hi).pow k
      surj := by
        intro z
        induction z using WithZero.recZeroCoe with
        | zero => exact ⟨⟨0, 1⟩, by simp⟩
        | coe m =>
          obtain ⟨k, hk⟩ := clear_denominators ι i hi m.toAdd
          refine ⟨⟨(Multiplicative.ofAdd ⟨m.toAdd.val +
            k • (denominatorExponent ι I J i hi).val, hk⟩ :
            Multiplicative (exponentMonoid ι I)),
            ⟨denominator ι I J i hi ^ k, ⟨k, rfl⟩⟩⟩, ?_⟩
          change (m : Coordinates ι J) * inclusion ι h (denominator ι I J i hi ^ k) = _
          rw [map_pow]
          change (m : Coordinates ι J) *
            ((Multiplicative.ofAdd ⟨(denominatorExponent ι I J i hi).val, _⟩ :
              Multiplicative (exponentMonoid ι J)) : Coordinates ι J) ^ k = _
          rw [← WithZero.coe_pow, ← WithZero.coe_mul]
          apply congrArg WithZero.coe
          apply Subtype.ext
          rfl
      exists_of_eq := by
        intro a b hab
        exact ⟨1, by simpa using inclusion_injective ι h hab⟩ }

/-- The intrinsic overlap monoid is the native principal localization. -/
def localizationEquiv {I J : Finset ι} (h : I ⊆ J) (i : ι) (hi : i ∈ I) :
    Localization (Submonoid.powers (denominator ι I J i hi)) ≃* Coordinates ι J :=
  Localization.mulEquivOfQuotient (localizationMap ι h i hi)

@[simp] theorem localizationEquiv_of {I J : Finset ι} (h : I ⊆ J) (i : ι)
    (hi : i ∈ I) (a : Coordinates ι I) :
    localizationEquiv ι h i hi (PointedMonoidLocalization.of _ a) = inclusion ι h a :=
  Localization.mulEquivOfQuotient_monoidOf (f := localizationMap ι h i hi) a

/-- The localization equivalence in the public category of pointed monoids. -/
def localizationIso {I J : Finset ι} (h : I ⊆ J) (i : ι) (hi : i ∈ I) :
    CategoryTheory.Iso
      (PointedCommMonCat.of (Localization (Submonoid.powers (denominator ι I J i hi))))
      (PointedCommMonCat.of (Coordinates ι J)) where
  hom := { (localizationEquiv ι h i hi).toMonoidHom with
    map_zero' := map_zero (localizationEquiv ι h i hi) }
  inv := { (localizationEquiv ι h i hi).symm.toMonoidHom with
    map_zero' := map_zero (localizationEquiv ι h i hi).symm }
  hom_inv_id := by
    apply MonoidWithZeroHom.ext
    intro a
    exact (localizationEquiv ι h i hi).symm_apply_apply a
  inv_hom_id := by
    apply MonoidWithZeroHom.ext
    intro a
    exact (localizationEquiv ι h i hi).apply_symm_apply a

/-- The regular homogeneous ratio as a pointed coordinate. -/
def ratioCoordinate (I : Finset ι) (i : ι) (hi : i ∈ I) (j : ι) : Coordinates ι I :=
  (Multiplicative.ofAdd ⟨ratio ι i j, ratio_mem ι hi j⟩ : Multiplicative (exponentMonoid ι I))

@[simp] theorem inclusion_ratioCoordinate {I J : Finset ι} (h : I ⊆ J)
    (i : ι) (hi : i ∈ I) (j : ι) :
    inclusion ι h (ratioCoordinate ι I i hi j) = ratioCoordinate ι J i (h hi) j := rfl

/-- Ratios of two inverted coordinates are units. -/
theorem ratioCoordinate_isUnit (I : Finset ι) (i j : ι) (hi : i ∈ I) (hj : j ∈ I) :
    IsUnit (ratioCoordinate ι I i hi j) := by
  have he : ratioCoordinate ι I i hi j * ratioCoordinate ι I j hj i = 1 := by
    rw [ratioCoordinate, ratioCoordinate, ← WithZero.coe_mul, ← WithZero.coe_one]
    apply congrArg WithZero.coe
    apply Subtype.ext
    exact (ratio_add ι i j i).trans (ratio_self ι i)
  exact ⟨⟨_, _, he, by simpa [mul_comm] using he⟩, rfl⟩

/-- The single localization denominator is the product of the new ratios. -/
theorem denominator_eq_prod (I J : Finset ι) (i : ι) (hi : i ∈ I) :
    denominator ι I J i hi = ∏ j ∈ J \ I, ratioCoordinate ι I i hi j := by
  unfold denominator denominatorExponent ratioCoordinate
  generalize J \ I = s
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj, Finset.prod_insert hj]
    rw [← ih, ← WithZero.coe_mul]
    rfl

/-- Membership in a principal chart is coordinatewise invertibility at its prime. -/
theorem denominator_not_mem_iff (I J : Finset ι) (i : ι) (hi : i ∈ I)
    (p : PointedMonoidSpectrum.Prime (Coordinates ι I)) :
    denominator ι I J i hi ∉ p ↔ ∀ j ∈ J, ratioCoordinate ι I i hi j ∉ p := by
  rw [denominator_eq_prod]
  have hp (s : Finset ι) : (∏ j ∈ s, ratioCoordinate ι I i hi j) ∉ p ↔
      ∀ j ∈ s, ratioCoordinate ι I i hi j ∉ p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.prod_insert hj, PointedMonoidSpectrum.mul_mem_iff,
        not_or, ih, Finset.mem_insert, forall_eq_or_imp]
  rw [hp]
  constructor
  · intro hs j hj
    by_cases hjI : j ∈ I
    · exact PointedMonoidSpectrum.not_mem_of_isUnit p (ratioCoordinate_isUnit ι I i j hi hjI)
    · exact hs j (Finset.mem_sdiff.mpr ⟨hj, hjI⟩)
  · intro hs j hj
    exact hs j (Finset.mem_sdiff.mp hj).1

/-- A maximal chart has freely chosen natural exponents away from its pivot. -/
def affineExponentEquiv (i : ι) : exponentMonoid ι {i} ≃+ ({j : ι // j ≠ i} → ℕ) where
  toFun m j := (m.val.val j.val).toNat
  invFun f := ⟨restore ι i (fun j => (f j : ℤ)), by
    intro j hj
    have hji : j ≠ i := by simpa using hj
    rw [restore_apply ι i _ ⟨j, hji⟩]
    exact Int.natCast_nonneg _⟩
  left_inv m := by
    apply Subtype.ext
    apply lattice_ext_away ι i
    intro j hj
    rw [restore_apply ι i _ ⟨j, hj⟩]
    exact Int.toNat_of_nonneg (m.property j (by simpa using hj))
  right_inv f := by
    funext j
    change ((restore ι i _).val j.val).toNat = f j
    rw [restore_apply ι i _ j]
    exact Int.toNat_natCast _
  map_add' a b := by
    funext j
    exact Int.toNat_add (a.property j.val (by simpa using j.property))
      (b.property j.val (by simpa using j.property))

/-- Finite natural coordinate functions agree with the existing finitely supported coordinates. -/
def affineFinsuppEquiv (i : ι) : exponentMonoid ι {i} ≃+ ({j : ι // j ≠ i} →₀ ℕ) :=
  (affineExponentEquiv ι i).trans
    ({ toEquiv := Finsupp.equivFunOnFinite
       map_add' := fun _ _ => rfl } : ({j : ι // j ≠ i} →₀ ℕ) ≃+
         ({j : ι // j ≠ i} → ℕ)).symm

/-- A standard projective chart recovers the public free pointed coordinate monoid. -/
def affineCoordinateIso (i : ι) :
    CategoryTheory.Iso (PointedCommMonCat.of (Coordinates ι {i}))
      (PointedCommMonCat.of (PointedMonoidAffineSpace.Coordinates {j : ι // j ≠ i})) where
  hom := WithZero.map' (affineFinsuppEquiv ι i).toMultiplicative.toMonoidHom
  inv := WithZero.map' (affineFinsuppEquiv ι i).symm.toMultiplicative.toMonoidHom
  hom_inv_id := by
    apply MonoidWithZeroHom.ext
    intro x
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe m =>
      change ((Multiplicative.ofAdd ((affineFinsuppEquiv ι i).symm
        (affineFinsuppEquiv ι i m.toAdd)) : Multiplicative (exponentMonoid ι {i})) :
        Coordinates ι {i}) = m
      rw [AddEquiv.symm_apply_apply]
      rfl
  inv_hom_id := by
    apply MonoidWithZeroHom.ext
    intro x
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe m =>
      change ((Multiplicative.ofAdd ((affineFinsuppEquiv ι i)
        ((affineFinsuppEquiv ι i).symm m.toAdd)) : Multiplicative ({j : ι // j ≠ i} →₀ ℕ)) :
        PointedMonoidAffineSpace.Coordinates {j : ι // j ≠ i}) = m
      rw [AddEquiv.apply_symm_apply]
      rfl

/-- The homogeneous ratio is the corresponding free affine generator. -/
theorem affineFinsuppEquiv_ratio (i : ι) (j : {j : ι // j ≠ i}) :
    affineFinsuppEquiv ι i ⟨ratio ι i j.val, ratio_mem ι (Finset.mem_singleton_self i) j.val⟩ =
      Finsupp.single j 1 := by
  ext k
  change ((ratio ι i j.val).val k.val).toNat = Finsupp.single j 1 k
  rw [ratio_apply]
  simp only [ite_eq_right k.property, sub_zero, Finsupp.single_apply]
  by_cases h : k = j
  · subst k
    simp
  · have hk : k.val ≠ j.val := fun he => h (Subtype.ext he)
    simp [hk, Ne.symm h]

/-- The free-coordinate comparison sends each regular ratio to the named coordinate. -/
theorem affineCoordinateIso_ratio (i : ι) (j : {j : ι // j ≠ i}) :
    (affineCoordinateIso ι i).hom (ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val) =
      PointedMonoidAffineSpace.coordinate j := by
  change ((Multiplicative.ofAdd (affineFinsuppEquiv ι i
    ⟨ratio ι i j.val, ratio_mem ι (Finset.mem_singleton_self i) j.val⟩) :
    Multiplicative ({j : ι // j ≠ i} →₀ ℕ)) : PointedMonoidAffineSpace.Coordinates {j : ι // j ≠ i}) = _
  rw [affineFinsuppEquiv_ratio]
  rfl

@[simp] theorem ratioCoordinate_self (I : Finset ι) (i : ι) (hi : i ∈ I) :
    ratioCoordinate ι I i hi i = 1 := by
  unfold ratioCoordinate
  rw [← WithZero.coe_one]
  apply congrArg WithZero.coe
  apply Subtype.ext
  exact ratio_self ι i

/-- A double-chart inclusion inverts its single homogeneous ratio, also on the diagonal. -/
theorem denominator_pair (i j : ι) :
    denominator ι {i} {i, j} i (Finset.mem_singleton_self i) =
      ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j := by
  unfold denominator ratioCoordinate
  apply congrArg WithZero.coe
  apply Subtype.ext
  apply lattice_ext_away ι i
  intro k hk
  change (denominatorExponent ι {i} {i, j} i (Finset.mem_singleton_self i)).val.val k =
    (ratio ι i j).val k
  rw [denominatorExponent_apply ι {i} {i, j} i (Finset.mem_singleton_self i) k (by simpa using hk),
    ratio_apply]
  simp [hk]

@[simp] theorem localizationIso_inv_inclusion {I J : Finset ι} (h : I ⊆ J)
    (i : ι) (hi : i ∈ I) (a : Coordinates ι I) :
    (localizationIso ι h i hi).inv (inclusion ι h a) =
      PointedMonoidLocalization.of (Submonoid.powers (denominator ι I J i hi)) a := by
  change (localizationEquiv ι h i hi).symm (inclusion ι h a) = _
  apply (localizationEquiv ι h i hi).injective
  rw [MulEquiv.apply_symm_apply, localizationEquiv_of]

/-- Regular ratios satisfy the actual change-of-pivot multiplication law. -/
theorem ratioCoordinate_relation (I : Finset ι) (i j k : ι) (hi : i ∈ I) (hj : j ∈ I) :
    ratioCoordinate ι I j hj k * ratioCoordinate ι I i hi j = ratioCoordinate ι I i hi k := by
  unfold ratioCoordinate
  rw [← WithZero.coe_mul]
  apply congrArg WithZero.coe
  apply Subtype.ext
  change ratio ι j k + ratio ι i j = ratio ι i k
  rw [add_comm]
  exact ratio_add ι i j k

/-- Free affine generators recover the regular ratios in the lattice chart. -/
theorem affineCoordinateIso_inv_coordinate (i : ι) (j : {j : ι // j ≠ i}) :
    (affineCoordinateIso ι i).inv (PointedMonoidAffineSpace.coordinate j) =
      ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val := by
  have h := affineCoordinateIso_ratio ι i j
  have hh := congrArg (fun x => (affineCoordinateIso ι i).inv x) h
  have hc := congrArg (fun f : Coordinates ι {i} →*₀ Coordinates ι {i} =>
    f (ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val))
      (affineCoordinateIso ι i).hom_inv_id
  exact hh.symm.trans hc

/-- Maps from a maximal chart are determined by its homogeneous ratios. -/
theorem coordinateHom_ext (i : ι) {M : Type v} [CommMonoidWithZero M]
    {f g : Coordinates ι {i} →*₀ M}
    (h : ∀ j : {j : ι // j ≠ i},
      f (ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val) =
      g (ratioCoordinate ι {i} i (Finset.mem_singleton_self i) j.val)) : f = g := by
  have he : f.comp (affineCoordinateIso ι i).inv = g.comp (affineCoordinateIso ι i).inv := by
    apply PointedMonoidAffineSpace.hom_ext
    intro j
    change f ((affineCoordinateIso ι i).inv (PointedMonoidAffineSpace.coordinate j)) =
      g ((affineCoordinateIso ι i).inv (PointedMonoidAffineSpace.coordinate j))
    have hj := affineCoordinateIso_inv_coordinate ι i j
    simp only [CategoryTheory.ConcreteCategory.hom] at hj ⊢
    rw [hj]
    exact h j
  apply MonoidWithZeroHom.ext
  intro a
  have hh := congrArg (fun q : PointedMonoidAffineSpace.Coordinates {j : ι // j ≠ i} →*₀ M =>
    q ((affineCoordinateIso ι i).hom a)) he
  have hc := congrArg (fun q : Coordinates ι {i} →*₀ Coordinates ι {i} => q a)
    (affineCoordinateIso ι i).hom_inv_id
  change (affineCoordinateIso ι i).inv ((affineCoordinateIso ι i).hom a) = a at hc
  simp only [CategoryTheory.ConcreteCategory.hom] at hc hh
  simpa only [MonoidWithZeroHom.comp_apply, hc] using hh

/-- Either coordinate chart of P¹ has one remaining free coordinate. -/
instance lineRemainingSubsingleton (i : Fin 2) : Subsingleton {j : Fin 2 // j ≠ i} where
  allEq := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    apply Subtype.ext
    fin_cases i <;> fin_cases a <;> fin_cases b <;> simp_all
    all_goals first | exact (ha rfl).elim | exact (hb rfl).elim

/-- The other homogeneous coordinate in dimension one. -/
def lineOther (i : Fin 2) : {j : Fin 2 // j ≠ i} :=
  ⟨i.rev, by fin_cases i <;> decide⟩

/-- Each lattice chart of P¹ recovers the named free pointed monoid. -/
def lineCoordinateIso (i : Fin 2) :
    (.of (Coordinates (Fin 2) {i}) : PointedCommMonCat) ≅ .of Free :=
  affineCoordinateIso (Fin 2) i ≪≫ PointedMonoidAffineSpace.rankOneCoordinatesIso (lineOther i)

/-- The P¹ double overlap records the exponent of its named Laurent coordinate. -/
def lineOverlapExponentEquiv : exponentMonoid (Fin 2) {0, 1} ≃+ ℤ where
  toFun m := m.val.val 1
  invFun n := ⟨n • ratio (Fin 2) 0 1, by
    intro j hj
    fin_cases j <;> simp at hj⟩
  left_inv m := by
    apply Subtype.ext
    apply lattice_ext_away (Fin 2) 0
    intro j hj
    fin_cases j
    · exact (hj rfl).elim
    · simp [ratio_apply]
  right_inv n := by simp [ratio_apply]
  map_add' _ _ := rfl

/-- The actual double-chart monoid is the named Laurent monoid. -/
def lineOverlapCoordinatesIso :
    (.of (Coordinates (Fin 2) {0, 1}) : PointedCommMonCat) ≅ .of Laurent where
  hom := WithZero.map' lineOverlapExponentEquiv.toMultiplicative.toMonoidHom
  inv := WithZero.map' lineOverlapExponentEquiv.symm.toMultiplicative.toMonoidHom
  hom_inv_id := by
    apply MonoidWithZeroHom.ext
    intro x
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe x => exact congrArg WithZero.coe (lineOverlapExponentEquiv.symm_apply_apply x)
  inv_hom_id := by
    apply MonoidWithZeroHom.ext
    intro x
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe x => exact congrArg WithZero.coe (lineOverlapExponentEquiv.apply_symm_apply x)

/-- The named affine generator is the ratio with the other coordinate. -/
theorem lineCoordinateIso_inv_generator (i : Fin 2) :
    (lineCoordinateIso i).inv generator =
      ratioCoordinate (Fin 2) {i} i (Finset.mem_singleton_self i) (lineOther i).val := by
  change (affineCoordinateIso (Fin 2) i).inv
    ((PointedMonoidAffineSpace.rankOneCoordinatesIso (lineOther i)).inv generator) = _
  change (affineCoordinateIso (Fin 2) i).inv
    ((freeHomEquiv _).symm (PointedMonoidAffineSpace.coordinate (lineOther i)) generator) = _
  rw [freeHomEquiv_symm_generator]
  exact affineCoordinateIso_inv_coordinate (Fin 2) i (lineOther i)

/-- The zero-chart coordinate restricts to the positive Laurent generator. -/
theorem lineOverlap_left :
    (lineOverlapCoordinatesIso.hom.comp (inclusion (Fin 2)
      (by simp : ({0} : Finset (Fin 2)) ⊆ {0, 1}))).comp (lineCoordinateIso 0).inv =
      PointedMonoidProjectiveLine.coordinateInclusion := by
  apply (freeHomEquiv Laurent).injective
  change lineOverlapCoordinatesIso.hom (inclusion (Fin 2) (by simp)
    ((lineCoordinateIso 0).inv generator)) = _
  rw [lineCoordinateIso_inv_generator]
  rfl

/-- The infinity-chart coordinate restricts to the inverse Laurent generator. -/
theorem lineOverlap_right :
    (lineOverlapCoordinatesIso.hom.comp (inclusion (Fin 2)
      (by simp : ({1} : Finset (Fin 2)) ⊆ {0, 1}))).comp (lineCoordinateIso 1).inv =
      PointedMonoidProjectiveLine.inversionMap.comp PointedMonoidProjectiveLine.coordinateInclusion := by
  apply (freeHomEquiv Laurent).injective
  change lineOverlapCoordinatesIso.hom (inclusion (Fin 2) (by simp)
    ((lineCoordinateIso 1).inv generator)) = _
  rw [lineCoordinateIso_inv_generator]
  rfl

/-- Rational cocharacters pair additively with the integral degree-zero character lattice. -/
abbrev Cocharacter := Lattice ι →+ ℚ

/-- The image of a homogeneous coordinate ray in the cocharacter space. -/
def coordinateRay (i : ι) : Cocharacter ι where
  toFun m := (m.val i : ℚ)
  map_zero' := by simp
  map_add' a b := by simp

@[simp] theorem coordinateRay_ratio (i j k : ι) :
    coordinateRay ι k (ratio ι i j) = (if k = j then 1 else 0) - (if k = i then 1 else 0) := by
  simp [coordinateRay, ratio_apply]

/-- The standard rational cone where every coordinate in `I` attains the minimum.
For the projective fan only nonempty `I` are used. -/
def cone (I : Finset ι) : PointedCone ℚ (Cocharacter ι) where
  carrier := {f | ∀ i ∈ I, ∀ j, 0 ≤ f (ratio ι i j)}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg i hi j
    exact add_nonneg (hf i hi j) (hg i hi j)
  smul_mem' := by
    intro r f hf i hi j
    change 0 ≤ (r : ℚ) * f (ratio ι i j)
    exact mul_nonneg r.property (hf i hi j)

@[simp] theorem mem_cone (I : Finset ι) (f : Cocharacter ι) :
    f ∈ cone ι I ↔ ∀ i ∈ I, ∀ j, 0 ≤ f (ratio ι i j) := Iff.rfl

/-- Enlarging the set of minimizing coordinates passes to a subcone. -/
theorem cone_antitone {I J : Finset ι} (h : I ⊆ J) : cone ι J ≤ cone ι I :=
  fun _ hf i hi j => hf i (h hi) j

/-- Intersections of standard fan cones are the cones of the union index. -/
theorem cone_intersection (I J : Finset ι) : cone ι I ⊓ cone ι J = cone ι (I ∪ J) := by
  ext f
  simp only [Submodule.mem_inf, mem_cone, Finset.mem_union]
  constructor
  · rintro ⟨hI, hJ⟩ i (hi | hi) j
    · exact hI i hi j
    · exact hJ i hi j
  · intro h
    exact ⟨fun i hi j => h i (Or.inl hi) j, fun i hi j => h i (Or.inr hi) j⟩

/-- The regular chart cone has all coordinate rays outside the inverted index. -/
theorem coordinateRay_mem_cone (I : Finset ι) {k : ι} (hk : k ∉ I) :
    coordinateRay ι k ∈ cone ι I := by
  intro i hi j
  have hki : k ≠ i := fun h => hk (h ▸ hi)
  rw [coordinateRay_ratio]
  simp only [ite_eq_right hki, sub_zero]
  split_ifs <;> norm_num

/-- Two minimizing coordinates have zero relative cocharacter value. -/
theorem cone_ratio_eq_zero {I : Finset ι} {f : Cocharacter ι} (hf : f ∈ cone ι I)
    {i j : ι} (hi : i ∈ I) (hj : j ∈ I) : f (ratio ι i j) = 0 := by
  have h := congrArg f (ratio_add ι i j i)
  rw [map_add, ratio_self, map_zero] at h
  have h₁ := hf i hi j
  have h₂ := hf j hj i
  linarith

/-- Every inclusion of nonempty standard cones is a native convex-cone face. -/
theorem cone_isFace {I J : Finset ι} (h : I ⊆ J) (hI : I.Nonempty) :
    (cone ι J).IsFaceOf (cone ι I) := by
  refine ⟨cone_antitone ι h, ?_⟩
  intro f g a hf hg ha hfg
  obtain ⟨i, hi⟩ := hI
  intro j hj k
  have hz := cone_ratio_eq_zero ι hfg (h hi) hj
  change a * f (ratio ι i j) + g (ratio ι i j) = 0 at hz
  have hfij := hf i hi j
  have hgij := hg i hi j
  have hzero : f (ratio ι i j) = 0 := by nlinarith
  have he := congrArg f (ratio_add ι i j k)
  rw [map_add, hzero, zero_add] at he
  rw [he]
  exact hf i hi k

/-- Rational cocharacters are determined by their values on ratios to one pivot. -/
theorem cocharacter_ext (i : ι) {f g : Cocharacter ι}
    (h : ∀ j, f (ratio ι i j) = g (ratio ι i j)) : f = g := by
  apply AddMonoidHom.ext
  intro m
  have hm := (latticeEquiv ι i).left_inv m
  change restore ι i (fun j => m.val j.val) = m at hm
  rw [← hm]
  simp only [restore, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro j _
  rw [h]

/-- The full homogeneous index represents the zero cone. -/
theorem cone_univ : cone ι Finset.univ = ⊥ := by
  apply le_antisymm
  · intro f hf
    change f = 0
    by_cases hι : Nonempty ι
    · obtain ⟨i⟩ := hι
      apply cocharacter_ext ι i
      intro j
      exact cone_ratio_eq_zero ι hf (Finset.mem_univ _) (Finset.mem_univ _)
    · let : IsEmpty ι := not_nonempty_iff.mp hι
      apply AddMonoidHom.ext
      intro m
      have hm : m = 0 := Subtype.ext (funext fun i => isEmptyElim i)
      simp [hm]
  · exact bot_le

/-- Every rational cocharacter is a linear combination of the rays away from a pivot. -/
theorem cocharacter_expansion (i : ι) (f : Cocharacter ι) :
    f = ∑ j : {j : ι // j ≠ i}, f (ratio ι i j.val) • coordinateRay ι j.val := by
  apply cocharacter_ext ι i
  intro k
  rw [AddMonoidHom.finsetSum_apply]
  change f (ratio ι i k) = ∑ j : {j : ι // j ≠ i},
    f (ratio ι i j.val) * coordinateRay ι j.val (ratio ι i k)
  by_cases hki : k = i
  · subst k
    simp [ratio_self]
  · rw [Finset.sum_eq_single ⟨k, hki⟩]
    · simp [coordinateRay_ratio, hki]
    · intro j _ hj
      have hjk : j.val ≠ k := fun h => hj (Subtype.ext h)
      simp [coordinateRay_ratio, j.property, hjk]
    · simp

/-- The nonempty cones cover the entire rational cocharacter space. -/
theorem cones_complete [Nonempty ι] (f : Cocharacter ι) : ∃ i, f ∈ cone ι {i} := by
  classical
  let p : ι := Classical.choice inferInstance
  obtain ⟨i, hi⟩ := Finite.exists_min (fun j => f (ratio ι p j))
  refine ⟨i, ?_⟩
  intro j hj k
  have hji : j = i := Finset.mem_singleton.mp hj
  subst j
  have h := congrArg f (ratio_add ι p i k)
  rw [map_add] at h
  have hk := hi k
  linarith

/-- Integral characters nonnegative on a cone are exactly its gluing coordinate monoid. -/
theorem integral_dual (I : Finset ι) (hI : I.Nonempty) (m : Lattice ι) :
    m ∈ exponentMonoid ι I ↔ ∀ f ∈ cone ι I, 0 ≤ f m := by
  constructor
  · intro hm f hf
    obtain ⟨i, hi⟩ := hI
    rw [cocharacter_expansion ι i f, AddMonoidHom.finsetSum_apply]
    apply Finset.sum_nonneg
    intro j _
    change 0 ≤ f (ratio ι i j.val) * (m.val j.val : ℚ)
    by_cases hj : j.val ∈ I
    · rw [cone_ratio_eq_zero ι hf hi hj, zero_mul]
    · exact mul_nonneg (hf i hi j.val) (by exact_mod_cast hm j.val hj)
  · intro hm j hj
    have h := hm (coordinateRay ι j) (coordinateRay_mem_cone ι I hj)
    change 0 ≤ (m.val j : ℚ) at h
    exact_mod_cast h

/-- Every standard cone is generated by its finite set of coordinate rays. -/
theorem cone_eq_span (I : Finset ι) (hI : I.Nonempty) :
    cone ι I = Submodule.span (Nonneg ℚ) (coordinateRay ι '' {j | j ∉ I}) := by
  apply le_antisymm
  · intro f hf
    obtain ⟨i, hi⟩ := hI
    rw [cocharacter_expansion ι i f]
    apply Submodule.sum_mem
    intro j _
    by_cases hj : j.val ∈ I
    · rw [cone_ratio_eq_zero ι hf hi hj, zero_smul]
      exact Submodule.zero_mem _
    · have hr : coordinateRay ι j.val ∈
          Submodule.span (Nonneg ℚ) (coordinateRay ι '' {j | j ∉ I}) :=
        Submodule.subset_span ⟨j.val, hj, rfl⟩
      exact Submodule.smul_mem _ (⟨f (ratio ι i j.val), hf i hi j.val⟩ : Nonneg ℚ) hr
  · apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact coordinateRay_mem_cone ι I hj

/-- Standard projective cones contain no nonzero line. -/
theorem cone_salient (I : Finset ι) (hI : I.Nonempty) :
    (cone ι I).toConvexCone.Salient := by
  intro f hf hne hneg
  apply hne
  obtain ⟨i, hi⟩ := hI
  apply cocharacter_ext ι i
  intro j
  have hp := hf i hi j
  have hn := hneg i hi j
  change 0 ≤ -f (ratio ι i j) at hn
  change f (ratio ι i j) = 0
  linarith

/-- The cone is rational polyhedral: finitely many integral coordinate rays generate it. -/
theorem cone_finitelyGenerated (I : Finset ι) (hI : I.Nonempty) : (cone ι I).FG := by
  rw [cone_eq_span ι I hI]
  exact Submodule.fg_span ((Set.toFinite {j : ι | j ∉ I}).image (coordinateRay ι))

/-- A coefficient at a ray omitted by a face must vanish on every element of that face. -/
theorem face_coefficient_zero {I : Finset ι} {F : PointedCone ℚ (Cocharacter ι)}
    (hF : F.IsFaceOf (cone ι I)) {i : ι} (hi : i ∈ I) {f : Cocharacter ι} (hf : f ∈ F)
    (j : ι) (hj : coordinateRay ι j ∉ F) : f (ratio ι i j) = 0 := by
  have hfC := hF.le hf
  by_cases hjI : j ∈ I
  · exact cone_ratio_eq_zero ι hfC hi hjI
  have hji : j ≠ i := fun h => hjI (h ▸ hi)
  have ht (k : {k : ι // k ≠ i}) :
      f (ratio ι i k.val) • coordinateRay ι k.val ∈ cone ι I := by
    by_cases hk : k.val ∈ I
    · rw [cone_ratio_eq_zero ι hfC hi hk, zero_smul]
      exact Submodule.zero_mem _
    · exact PointedCone.smul_mem _ (hfC i hi k.val) (coordinateRay_mem_cone ι I hk)
  have hs : (∑ k : {k : ι // k ≠ i}, f (ratio ι i k.val) • coordinateRay ι k.val) ∈ F := by
    rw [← cocharacter_expansion ι i f]
    exact hf
  have htF := hF.mem_of_sum_mem ht hs ⟨j, hji⟩
  by_contra hne
  have hp : 0 < f (ratio ι i j) := lt_of_le_of_ne (hfC i hi j) (Ne.symm hne)
  exact hj ((PointedCone.smul_mem_iff F hp).mp htF)

/-- Every native face is again a standard fan cone, not only the listed intersections. -/
theorem cone_faces {I : Finset ι} (hI : I.Nonempty) {F : PointedCone ℚ (Cocharacter ι)}
    (hF : F.IsFaceOf (cone ι I)) : ∃ J, I ⊆ J ∧ F = cone ι J := by
  classical
  let J := I ∪ Finset.univ.filter (fun j => coordinateRay ι j ∉ F)
  have hIJ : I ⊆ J := Finset.subset_union_left
  refine ⟨J, hIJ, le_antisymm ?_ ?_⟩
  · intro f hf j hj k
    obtain ⟨i, hi⟩ := hI
    have hfC := hF.le hf
    have hj' : j ∈ I ∨ coordinateRay ι j ∉ F := by simpa [J] using hj
    rcases hj' with hjI | hjF
    · exact hfC j hjI k
    · have hz := face_coefficient_zero ι hF hi hf j hjF
      have he := congrArg f (ratio_add ι i j k)
      rw [map_add, hz, zero_add] at he
      rw [he]
      exact hfC i hi k
  · rw [cone_eq_span ι J (hI.mono hIJ)]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    by_contra hnot
    exact hj (Finset.mem_union_right I (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩))

/-- Pull homogeneous characters back along a permutation of the coordinate labels. -/
def permuteLattice (σ : Equiv.Perm ι) : Lattice ι ≃+ Lattice ι where
  toFun m := ⟨fun j => m.val (σ j), by
    change ∑ j, m.val (σ j) = 0
    rw [Equiv.sum_comp σ]
    exact m.property⟩
  invFun m := ⟨fun j => m.val (σ.symm j), by
    change ∑ j, m.val (σ.symm j) = 0
    rw [Equiv.sum_comp σ.symm]
    exact m.property⟩
  left_inv m := Subtype.ext (funext fun j => by simp)
  right_inv m := Subtype.ext (funext fun j => by simp)
  map_add' _ _ := rfl

omit [DecidableEq ι] in
@[simp] theorem permuteLattice_apply (σ : Equiv.Perm ι) (m : Lattice ι) (j : ι) :
    (permuteLattice ι σ m).val j = m.val (σ j) := rfl

/-- Homogeneous coordinate ratios transform by their actual labels. -/
theorem permuteLattice_ratio (σ : Equiv.Perm ι) (i j : ι) :
    permuteLattice ι σ (ratio ι (σ i) (σ j)) = ratio ι i j := by
  apply Subtype.ext
  funext k
  simp [ratio_apply]

/-- The pointed coordinate map induced by a relabeling between compatible index sets. -/
def coordinateReindex (σ : Equiv.Perm ι) {I J : Finset ι}
    (h : ∀ k, σ k ∈ J → k ∈ I) : Coordinates ι J →*₀ Coordinates ι I :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun m => ⟨permuteLattice ι σ m.val, fun k hk =>
        m.property (σ k) (fun hj => hk (h k hj))⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

/-- The actual pullback of a maximal-chart coordinate monoid. -/
def chartReindex (σ : Equiv.Perm ι) (i : ι) : Coordinates ι {σ i} →*₀ Coordinates ι {i} :=
  coordinateReindex ι σ (fun _k hk => Finset.mem_singleton.mpr
    (σ.injective (Finset.mem_singleton.mp hk)))

/-- The actual pullback of a double-chart coordinate monoid. -/
def overlapReindex (σ : Equiv.Perm ι) (i j : ι) :
    Coordinates ι {σ i, σ j} →*₀ Coordinates ι {i, j} :=
  coordinateReindex ι σ (by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
    exact hk.imp (fun h => σ.injective h) (fun h => σ.injective h))

/-- Relabeling commutes with the first supplied overlap inclusion. -/
theorem reindex_inclusion_left (σ : Equiv.Perm ι) (i j : ι) :
    (inclusion ι (by simp : ({i} : Finset ι) ⊆ {i, j})).comp (chartReindex ι σ i) =
      (overlapReindex ι σ i j).comp
        (inclusion ι (by simp : ({σ i} : Finset ι) ⊆ {σ i, σ j})) := by
  apply MonoidWithZeroHom.ext
  intro x
  induction x using WithZero.recZeroCoe <;> rfl

/-- Relabeling commutes with the second supplied overlap inclusion. -/
theorem reindex_inclusion_right (σ : Equiv.Perm ι) (i j : ι) :
    (inclusion ι (by simp : ({j} : Finset ι) ⊆ {i, j})).comp (chartReindex ι σ j) =
      (overlapReindex ι σ i j).comp
        (inclusion ι (by simp : ({σ j} : Finset ι) ⊆ {σ i, σ j})) := by
  apply MonoidWithZeroHom.ext
  intro x
  induction x using WithZero.recZeroCoe <;> rfl

omit [DecidableEq ι] in
/-- The identity permutation acts as the actual identity coordinate map. -/
theorem chartReindex_refl (i : ι) : chartReindex ι (Equiv.refl ι) i = MonoidWithZeroHom.id _ := by
  apply MonoidWithZeroHom.ext
  intro x
  induction x using WithZero.recZeroCoe <;> rfl

omit [DecidableEq ι] in
/-- Pullback along successive permutations is composition of the actual coordinate maps. -/
theorem chartReindex_trans (σ τ : Equiv.Perm ι) (i : ι) :
    chartReindex ι (σ.trans τ) i = (chartReindex ι σ i).comp (chartReindex ι τ (σ i)) := by
  apply MonoidWithZeroHom.ext
  intro x
  induction x using WithZero.recZeroCoe <;> rfl

open CategoryTheory CategoryTheory.Limits

/-- Any pivot identifies the projective character lattice with a rank-n split torus lattice. -/
def torusCharacterEquiv (p : ι) : Lattice ι ≃+ ({j : ι // j ≠ p} →₀ ℤ) :=
  (latticeEquiv ι p).trans
    ({ toEquiv := Finsupp.equivFunOnFinite
       map_add' := fun _ _ => rfl } : ({j : ι // j ≠ p} →₀ ℤ) ≃+
         ({j : ι // j ≠ p} → ℤ)).symm

/-- The torus character associated to a regular monomial on any chart intersection. -/
def monomialCharacter (p : ι) (I : Finset ι) :
    Coordinates ι I →*₀ PointedMonoidTorus.Characters {j : ι // j ≠ p} :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    ((torusCharacterEquiv ι p).toAddMonoidHom.comp (exponentMonoid ι I).subtype))

/-- Characters of regular monomials agree under the actual chart restrictions. -/
theorem monomialCharacter_inclusion (p : ι) {I J : Finset ι} (h : I ⊆ J) :
    (monomialCharacter ι p J).comp (inclusion ι h) = monomialCharacter ι p I := by
  apply MonoidWithZeroHom.ext
  intro x
  induction x using WithZero.recZeroCoe <;> rfl

/-- The projective torus coaction multiplies a monomial by its own character. -/
def torusCoaction (p : ι) (I : Finset ι) :
    Coordinates ι I →*₀
      (PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) ⨿
        PointedCommMonCat.of (Coordinates ι I) : PointedCommMonCat) where
  toFun a := (coprod.inl : (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) : PointedCommMonCat) ⟶
      (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) ⨿ .of (Coordinates ι I)))
        (monomialCharacter ι p I a) *
    (coprod.inr : (.of (Coordinates ι I) : PointedCommMonCat) ⟶
      (.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) ⨿ .of (Coordinates ι I))) a
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by simp only [map_mul]; ac_rfl

/-- The coaction commutes with every supplied localization inclusion. -/
theorem torusCoaction_inclusion (p : ι) {I J : Finset ι} (h : I ⊆ J) :
    (torusCoaction ι p J).comp (inclusion ι h) =
      MonoidWithZeroHom.comp
        (coprod.map (𝟙 (PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})))
          (inclusion ι h : (.of (Coordinates ι I) : PointedCommMonCat) ⟶ .of (Coordinates ι J)))
        (torusCoaction ι p I) := by
  apply MonoidWithZeroHom.ext
  intro a
  have hc := congrArg (fun f : Coordinates ι I →*₀ PointedMonoidTorus.Characters {j : ι // j ≠ p} => f a)
    (monomialCharacter_inclusion ι p h)
  simp only [MonoidWithZeroHom.comp_apply, torusCoaction]
  let T := PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})
  let A := PointedCommMonCat.of (Coordinates ι I)
  let B := PointedCommMonCat.of (Coordinates ι J)
  have hl₀ : (coprod.inl : T ⟶ T ⨿ A) ≫ coprod.map (𝟙 T) (inclusion ι h : A ⟶ B) =
      (𝟙 T) ≫ (coprod.inl : T ⟶ T ⨿ B) := coprod.inl_map _ _
  have hr₀ : (coprod.inr : A ⟶ T ⨿ A) ≫ coprod.map (𝟙 T) (inclusion ι h : A ⟶ B) =
      (inclusion ι h : A ⟶ B) ≫ (coprod.inr : B ⟶ T ⨿ B) := coprod.inr_map _ _
  have hl := congrArg (fun f : T ⟶ T ⨿ B => f (monomialCharacter ι p I a)) hl₀
  have hr := congrArg (fun f : A ⟶ T ⨿ B => f a) hr₀
  change (coprod.inl : T ⟶ T ⨿ B) (monomialCharacter ι p J (inclusion ι h a)) *
      (coprod.inr : B ⟶ T ⨿ B) (inclusion ι h a) =
    (coprod.map (𝟙 T) (inclusion ι h : A ⟶ B) : T ⨿ A ⟶ T ⨿ B)
      ((coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I a) * (coprod.inr : A ⟶ T ⨿ A) a)
  change (coprod.map (𝟙 T) (inclusion ι h : A ⟶ B) : T ⨿ A ⟶ T ⨿ B)
    ((coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I a)) =
      (coprod.inl : T ⟶ T ⨿ B) (monomialCharacter ι p I a) at hl
  change (coprod.map (𝟙 T) (inclusion ι h : A ⟶ B) : T ⨿ A ⟶ T ⨿ B)
    ((coprod.inr : A ⟶ T ⨿ A) a) = (coprod.inr : B ⟶ T ⨿ B) (inclusion ι h a) at hr
  change monomialCharacter ι p J (inclusion ι h a) = monomialCharacter ι p I a at hc
  simp only [ConcreteCategory.hom] at hc hl hr ⊢
  rw [map_mul, hl, hr, hc]

/-- Relabeling the effective torus is the induced integral change of character basis. -/
def torusReindexEquiv (σ : Equiv.Perm ι) (p : ι) :
    ({j : ι // j ≠ σ p} →₀ ℤ) ≃+ ({j : ι // j ≠ p} →₀ ℤ) :=
  (torusCharacterEquiv ι (σ p)).symm.trans ((permuteLattice ι σ).trans (torusCharacterEquiv ι p))

/-- The effective torus comparison under homogeneous-coordinate permutations. -/
def torusReindexIso (σ : Equiv.Perm ι) (p : ι) :
    (.of (PointedMonoidTorus.Characters {j : ι // j ≠ σ p}) : PointedCommMonCat) ≅
      .of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) where
  hom := WithZero.map' (torusReindexEquiv ι σ p).toMultiplicative.toMonoidHom
  inv := WithZero.map' (torusReindexEquiv ι σ p).symm.toMultiplicative.toMonoidHom
  hom_inv_id := by
    apply MonoidWithZeroHom.ext
    intro x
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe x => exact congrArg WithZero.coe ((torusReindexEquiv ι σ p).symm_apply_apply x)
  inv_hom_id := by
    apply MonoidWithZeroHom.ext
    intro x
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe x => exact congrArg WithZero.coe ((torusReindexEquiv ι σ p).apply_symm_apply x)

/-- Monomial characters commute with the integral permutation of the projective lattice. -/
theorem monomialCharacter_reindex (σ : Equiv.Perm ι) (p i : ι) :
    (monomialCharacter ι p {i}).comp (chartReindex ι σ i) =
      (torusReindexIso ι σ p).hom.comp (monomialCharacter ι (σ p) {σ i}) := by
  apply MonoidWithZeroHom.ext
  intro x
  induction x using WithZero.recZeroCoe with
  | zero => rfl
  | coe x =>
    apply congrArg WithZero.coe
    change torusCharacterEquiv ι p (permuteLattice ι σ x.val) =
      torusCharacterEquiv ι p (permuteLattice ι σ
        ((torusCharacterEquiv ι (σ p)).symm (torusCharacterEquiv ι (σ p) x.val)))
    rw [AddEquiv.symm_apply_apply]

/-- Naturality of the monomial coaction under a compatible torus and chart map. -/
theorem torusCoaction_map (p q : ι) (I J : Finset ι)
    (f : Coordinates ι J →*₀ Coordinates ι I)
    (t : PointedMonoidTorus.Characters {j : ι // j ≠ q} →*₀ PointedMonoidTorus.Characters {j : ι // j ≠ p})
    (h : (monomialCharacter ι p I).comp f = t.comp (monomialCharacter ι q J)) :
    (torusCoaction ι p I).comp f = MonoidWithZeroHom.comp
      (coprod.map (t : (.of (PointedMonoidTorus.Characters {j : ι // j ≠ q}) : PointedCommMonCat) ⟶
          .of (PointedMonoidTorus.Characters {j : ι // j ≠ p}))
        (f : (.of (Coordinates ι J) : PointedCommMonCat) ⟶ .of (Coordinates ι I)) :
        (PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ q}) ⨿ .of (Coordinates ι J)) ⟶
        (PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p}) ⨿ .of (Coordinates ι I)))
      (torusCoaction ι q J) := by
  let T := PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ p})
  let S := PointedCommMonCat.of (PointedMonoidTorus.Characters {j : ι // j ≠ q})
  let A := PointedCommMonCat.of (Coordinates ι I)
  let B := PointedCommMonCat.of (Coordinates ι J)
  have hl : (coprod.inl : S ⟶ S ⨿ B) ≫ coprod.map (t : S ⟶ T) (f : B ⟶ A) =
      (t : S ⟶ T) ≫ (coprod.inl : T ⟶ T ⨿ A) := coprod.inl_map _ _
  have hr : (coprod.inr : B ⟶ S ⨿ B) ≫ coprod.map (t : S ⟶ T) (f : B ⟶ A) =
      (f : B ⟶ A) ≫ (coprod.inr : A ⟶ T ⨿ A) := coprod.inr_map _ _
  apply MonoidWithZeroHom.ext
  intro x
  have hlx := congrArg (fun g : S ⟶ T ⨿ A => g (monomialCharacter ι q J x)) hl
  have hrx := congrArg (fun g : B ⟶ T ⨿ A => g x) hr
  have hx := congrArg (fun g : Coordinates ι J →*₀ T => g x) h
  change (coprod.map (t : S ⟶ T) (f : B ⟶ A) : S ⨿ B ⟶ T ⨿ A)
      ((coprod.inl : S ⟶ S ⨿ B) (monomialCharacter ι q J x)) =
    (coprod.inl : T ⟶ T ⨿ A) (t (monomialCharacter ι q J x)) at hlx
  change (coprod.map (t : S ⟶ T) (f : B ⟶ A) : S ⨿ B ⟶ T ⨿ A)
      ((coprod.inr : B ⟶ S ⨿ B) x) = (coprod.inr : A ⟶ T ⨿ A) (f x) at hrx
  change monomialCharacter ι p I (f x) = t (monomialCharacter ι q J x) at hx
  change (coprod.inl : T ⟶ T ⨿ A) (monomialCharacter ι p I (f x)) * (coprod.inr : A ⟶ T ⨿ A) (f x) =
    (coprod.map (t : S ⟶ T) (f : B ⟶ A) : S ⨿ B ⟶ T ⨿ A)
      ((coprod.inl : S ⟶ S ⨿ B) (monomialCharacter ι q J x) * (coprod.inr : B ⟶ S ⨿ B) x)
  simp only [ConcreteCategory.hom] at hx hlx hrx ⊢
  rw [map_mul, hlx, hrx, hx]

/-- A permuted chart ratio pulls back to the ratio with the original labels. -/
theorem chartReindex_ratio (σ : Equiv.Perm ι) (i j : ι) :
    chartReindex ι σ i (ratioCoordinate ι {σ i} (σ i) (Finset.mem_singleton_self _) (σ j)) =
      ratioCoordinate ι {i} i (Finset.mem_singleton_self _) j := by
  apply congrArg WithZero.coe
  apply Subtype.ext
  exact permuteLattice_ratio ι σ i j

/-- Coordinate permutations carry the actual rational cones to their relabeled cones. -/
theorem permute_cone (σ : Equiv.Perm ι) (I : Finset ι) (f : Cocharacter ι) :
    f.comp (permuteLattice ι σ).toAddMonoidHom ∈ cone ι (I.map σ.toEmbedding) ↔ f ∈ cone ι I := by
  constructor
  · intro h i hi j
    have hh := h (σ i) (Finset.mem_map.mpr ⟨i, hi, rfl⟩) (σ j)
    change 0 ≤ f (permuteLattice ι σ (ratio ι (σ i) (σ j))) at hh
    rwa [permuteLattice_ratio] at hh
  · intro h i hi j
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
    have hh := h k hk (σ.symm j)
    change 0 ≤ f (permuteLattice ι σ (ratio ι (σ k) j))
    have he := permuteLattice_ratio ι σ k (σ.symm j)
    simp only [Equiv.apply_symm_apply] at he
    rw [he]
    exact hh

end PointedMonoidProjectiveFan
