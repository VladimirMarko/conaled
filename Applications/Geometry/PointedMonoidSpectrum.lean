import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.GroupTheory.MonoidLocalization.Divisibility
import Applications.Geometry.PointedMonoidLocalization
import Mathlib.Topology.Bases

/-!
# Prime ideals of pointed commutative monoids

Ideals contain the absorbing zero. The trivial monoid consequently has empty
spectrum, and principal opens may be empty even for nontrivial monoids.
-/

universe u v
namespace PointedMonoidSpectrum
variable (A : Type u) [CommMonoidWithZero A]

/-- An absorbing subset containing zero; no additive closure is present. -/
structure Ideal where
  carrier : Set A
  zero_mem' : 0 ∈ carrier
  mul_mem' : ∀ a b, b ∈ carrier → a * b ∈ carrier

instance : SetLike (Ideal A) A where
  coe := Ideal.carrier
  coe_injective := by intro ⟨_, _, _⟩ ⟨_, _, _⟩ h; cases h; rfl

/-- A proper pointed ideal whose complement is multiplicatively closed. -/
structure Prime extends Ideal A where
  one_not_mem' : 1 ∉ carrier
  prime' : ∀ a b, a * b ∈ carrier → a ∈ carrier ∨ b ∈ carrier

instance : SetLike (Prime A) A where
  coe p := p.carrier
  coe_injective := by intro ⟨⟨_, _, _⟩, _, _⟩ ⟨⟨_, _, _⟩, _, _⟩ h; cases h; rfl

variable {A}
@[simp] theorem mem_carrier (p : Prime A) (a : A) : a ∈ p.carrier ↔ a ∈ p := Iff.rfl
@[simp] theorem zero_mem (p : Prime A) : (0 : A) ∈ p := p.zero_mem'
@[simp] theorem one_not_mem (p : Prime A) : (1 : A) ∉ p := p.one_not_mem'

theorem mul_mem_iff (p : Prime A) (a b : A) : a * b ∈ p ↔ a ∈ p ∨ b ∈ p := by
  refine ⟨p.prime' a b, ?_⟩
  rintro (h | h)
  · simpa [mul_comm] using p.mul_mem' b a h
  · exact p.mul_mem' a b h

/-- A prime containing a power also contains its base, including exponent zero. -/
theorem mem_of_pow_mem (p : Prime A) (a : A) (n : ℕ) : a ^ n ∈ p → a ∈ p := by
  induction n with
  | zero => intro h; exact False.elim (p.one_not_mem' (by simpa using h))
  | succ n ih =>
    intro h
    exact ((mul_mem_iff p (a ^ n) a).mp (by simpa [pow_succ] using h)).elim ih id

/-- Denominators at a prime are exactly the elements outside that prime. -/
def Prime.complement (p : Prime A) : Submonoid A where
  carrier := {a | a ∉ p}
  one_mem' := p.one_not_mem'
  mul_mem' ha hb h := ((mul_mem_iff p _ _).mp h).elim ha hb

/-- The prime localization, retaining native multiplicative localization. -/
abbrev Prime.Localization (p : Prime A) := _root_.Localization p.complement

/-- Pullback of a prime along any pointed monoid homomorphism. -/
def comap {B : Type v} [CommMonoidWithZero B] (f : A →*₀ B) (p : Prime B) : Prime A where
  carrier := f ⁻¹' (p : Set B)
  zero_mem' := by simp
  mul_mem' a b hb := by simpa using p.mul_mem' (f a) (f b) hb
  one_not_mem' := by simp
  prime' a b h := p.prime' (f a) (f b) (by simpa using h)

@[simp] theorem mem_comap {B : Type v} [CommMonoidWithZero B]
    (f : A →*₀ B) (p : Prime B) (a : A) : a ∈ comap f p ↔ f a ∈ p := Iff.rfl

@[simp] theorem comap_id (p : Prime A) : comap (MonoidWithZeroHom.id A) p = p := by
  apply SetLike.coe_injective
  rfl

@[simp] theorem comap_comp {B : Type v} {C : Type*}
    [CommMonoidWithZero B] [CommMonoidWithZero C]
    (f : A →*₀ B) (g : B →*₀ C) (p : Prime C) :
    comap (g.comp f) p = comap f (comap g p) := by
  apply SetLike.coe_injective
  rfl

/-- A principal open consists of the primes avoiding one element. -/
def basicOpen (a : A) : Set (Prime A) := {p | a ∉ p}

@[simp] theorem basicOpen_zero : basicOpen (0 : A) = ∅ := by ext p; simp [basicOpen]
@[simp] theorem basicOpen_one : basicOpen (1 : A) = Set.univ := by ext p; simp [basicOpen]
theorem basicOpen_mul (a b : A) : basicOpen (a * b) = basicOpen a ∩ basicOpen b := by
  ext p
  simp [basicOpen, mul_mem_iff, not_or]

/-- A nilpotent element has empty principal open, even in a nontrivial monoid. -/
theorem basicOpen_eq_empty_of_nilpotent {a : A} {n : ℕ} (h : a ^ n = 0) :
    basicOpen a = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact hp (mem_of_pow_mem p a n (h.symm ▸ p.zero_mem'))

/-- The zero prime exists when there are no zero divisors. -/
def zeroPrime [Nontrivial A] [NoZeroDivisors A] : Prime A where
  carrier := {0}
  zero_mem' := rfl
  mul_mem' a b hb := by
    change b = 0 at hb
    simp [hb]
  one_not_mem' := one_ne_zero
  prime' a b h := mul_eq_zero.mp h

instance : TopologicalSpace (Prime A) := TopologicalSpace.generateFrom (Set.range basicOpen)

theorem isOpen_basicOpen (a : A) : IsOpen (basicOpen a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

theorem basicOpen_basis : TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen (A := A))) := by
  have h := TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter
    (r := Set.range (basicOpen (A := A))) rfl (by
      rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨a * b, basicOpen_mul a b⟩)
  simpa only [Set.insert_eq_of_mem (show Set.univ ∈ Set.range (basicOpen (A := A)) from
    ⟨1, basicOpen_one⟩)] using h

/-- The underlying map of affine spectra is continuous. -/
theorem continuous_comap {B : Type v} [CommMonoidWithZero B] (f : A →*₀ B) :
    Continuous (comap f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨a, rfl⟩
  exact isOpen_basicOpen (f a)

/-- The trivial pointed monoid has no prime ideal. -/
instance [Subsingleton A] : IsEmpty (Prime A) :=
  ⟨fun p => p.one_not_mem' (Subsingleton.elim (0 : A) 1 ▸ p.zero_mem')⟩

/-- Nonunits form the unique closed-point prime in a nontrivial pointed monoid. -/
def closedPoint [Nontrivial A] : Prime A where
  carrier := {a | ¬ IsUnit a}
  zero_mem' := not_isUnit_zero
  mul_mem' a b hb h := hb (isUnit_of_mul_isUnit_right h)
  one_not_mem' := fun h => h isUnit_one
  prime' a b h := by
    simp only [Set.mem_ofPred_eq] at *
    by_contra! hn
    exact h (hn.1.mul hn.2)

/-- A unit cannot belong to a proper pointed ideal. -/
theorem not_mem_of_isUnit (p : Prime A) {a : A} (h : IsUnit a) : a ∉ p := by
  rcases h with ⟨a, rfl⟩
  intro ha
  have := p.mul_mem' (↑a⁻¹) (↑a) ha
  exact p.one_not_mem' (by simpa using this)

theorem basicOpen_eq_univ_of_isUnit {a : A} (h : IsUnit a) : basicOpen a = Set.univ := by
  ext p
  simp [basicOpen, not_mem_of_isUnit p h]

/-- Every open neighborhood of the closed point is the whole spectrum. -/
theorem open_eq_univ_of_closedPoint_mem [Nontrivial A] {U : Set (Prime A)}
    (hU : IsOpen U) (hp : closedPoint (A := A) ∈ U) : U = Set.univ := by
  obtain ⟨V, ⟨a, rfl⟩, ha, hsub⟩ := basicOpen_basis.exists_subset_of_mem_open hp hU
  have hu : IsUnit a := by
    change ¬¬ IsUnit a at ha
    exact not_not.mp ha
  exact Set.eq_univ_of_univ_subset (basicOpen_eq_univ_of_isUnit hu ▸ hsub)

/-- Every prime ideal lies inside the nonunit prime. -/
theorem subset_closedPoint [Nontrivial A] (p : Prime A) :
    (p : Set A) ⊆ (closedPoint (A := A) : Set A) := by
  intro a ha hunit
  exact not_mem_of_isUnit p hunit ha

/-- Every open cover of a nonempty affine monoid spectrum has a whole-space member. -/
theorem exists_eq_univ_of_cover [Nontrivial A] {ι : Type*}
    (U : ι → Set (Prime A)) (hU : ∀ i, IsOpen (U i)) (hcover : ⋃ i, U i = Set.univ) :
    ∃ i, U i = Set.univ := by
  have hp : closedPoint (A := A) ∈ ⋃ i, U i := hcover.symm ▸ Set.mem_univ _
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  exact ⟨i, open_eq_univ_of_closedPoint_mem (hU i) hi⟩

end PointedMonoidSpectrum

noncomputable section
open scoped Classical
open PointedMonoidAlgebra
namespace PointedMonoidSpectrum
variable {A : Type u} [CommMonoidWithZero A]

/-- Characteristic multiplicative map of a prime, with zero on the ideal. -/
def characteristic (p : Prime A) : A →*₀ Initial.{0} where
  toFun a := if a ∈ p then 0 else 1
  map_zero' := by simp
  map_one' := by simp
  map_mul' a b := by
    classical
    simp only [mul_mem_iff]
    by_cases ha : a ∈ p <;> by_cases hb : b ∈ p <;> simp [ha, hb]

@[simp] theorem characteristic_eq_zero (p : Prime A) (a : A) :
    characteristic p a = 0 ↔ a ∈ p := by
  classical
  change (if a ∈ p then (0 : Initial.{0}) else 1) = 0 ↔ _
  split_ifs <;> simp_all

variable (S : Submonoid A)

/-- A prime in a localization avoids the inverted elements. -/
theorem comap_localization_avoids (q : Prime (Localization S)) :
    S ≤ (comap (PointedMonoidLocalization.of S) q).complement := by
  intro a ha
  exact not_mem_of_isUnit q ((Localization.monoidOf S).map_units ⟨a, ha⟩)

/-- Prime membership of a fraction is prime membership of its numerator. -/
theorem mk_mem_iff (q : Prime (Localization S)) (a : A) (s : S) :
    (Localization.monoidOf S).mk' a s ∈ q ↔ PointedMonoidLocalization.of S a ∈ q := by
  have hu := not_mem_of_isUnit q ((Localization.monoidOf S).map_units s)
  have h := (Localization.monoidOf S).mk'_spec a s
  change (Localization.monoidOf S).mk' a s * PointedMonoidLocalization.of S s =
    PointedMonoidLocalization.of S a at h
  rw [← h, mul_mem_iff]
  exact (or_iff_left hu).symm

/-- Extend a prime disjoint from the denominators using its characteristic map. -/
def extend (p : Prime A) (hp : S ≤ p.complement) : Prime (Localization S) :=
  comap (PointedMonoidLocalization.lift S (characteristic p) (by
    intro s
    have hs := hp s.property
    change s.val ∉ p at hs
    change IsUnit (if s.val ∈ p then (0 : Initial.{0}) else 1)
    simpa [hs] using (isUnit_one : IsUnit (1 : Initial.{0})))) zeroPrime

@[simp] theorem of_mem_extend (p : Prime A) (hp : S ≤ p.complement) (a : A) :
    PointedMonoidLocalization.of S a ∈ extend S p hp ↔ a ∈ p := by
  change PointedMonoidLocalization.lift S (characteristic p) _
    (PointedMonoidLocalization.of S a) = 0 ↔ _
  rw [PointedMonoidLocalization.lift_of, characteristic_eq_zero]

@[simp] theorem mk_mem_extend (p : Prime A) (hp : S ≤ p.complement) (a : A) (s : S) :
    (Localization.monoidOf S).mk' a s ∈ extend S p hp ↔ a ∈ p := by
  rw [mk_mem_iff, of_mem_extend]

@[simp] theorem comap_extend (p : Prime A) (hp : S ≤ p.complement) :
    comap (PointedMonoidLocalization.of S) (extend S p hp) = p := by
  apply SetLike.coe_injective
  ext a
  exact of_mem_extend S p hp a

/-- Localized primes are determined by their inverse-image prime. -/
theorem comap_localization_injective :
    Function.Injective (comap (PointedMonoidLocalization.of S)) := by
  intro p q h
  apply SetLike.coe_injective
  ext z
  obtain ⟨a, s, rfl⟩ := (Localization.monoidOf S).mk'_surjective z
  change (Localization.monoidOf S).mk' a s ∈ p ↔ (Localization.monoidOf S).mk' a s ∈ q
  rw [mk_mem_iff, mk_mem_iff]
  exact Iff.of_eq (congrArg (fun p => a ∈ p) h)

/-- Primes of a localization are precisely primes avoiding its denominators. -/
def localizationEquiv : Prime (Localization S) ≃ {p : Prime A // S ≤ p.complement} where
  toFun q := ⟨comap (PointedMonoidLocalization.of S) q, comap_localization_avoids S q⟩
  invFun p := extend S p.val p.property
  left_inv q := comap_localization_injective S (comap_extend S _ _)
  right_inv p := Subtype.ext (comap_extend S p.val p.property)

/-- The prime classification respects the subspace topology, for arbitrary denominators. -/
def localizationHomeomorph : Prime (Localization S) ≃ₜ {p : Prime A // S ≤ p.complement} where
  toEquiv := localizationEquiv S
  continuous_toFun := (continuous_comap (PointedMonoidLocalization.of S)).subtype_mk _
  continuous_invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, s, rfl⟩ := (Localization.monoidOf S).mk'_surjective z
    convert (isOpen_basicOpen a).preimage continuous_subtype_val using 1
    ext p
    exact not_congr (mk_mem_extend S p.val p.property a s)

/-- Single-element localization has exactly the principal-open underlying space. -/
def principalHomeomorph (a : A) : Prime (Localization (Submonoid.powers a)) ≃ₜ basicOpen a :=
  (localizationHomeomorph (Submonoid.powers a)).trans
    (Homeomorph.setCongr (by
      ext p
      exact Submonoid.powers_le))

/-- The prime lying under the closed point of a nontrivial localization. -/
def localizationClosedPoint [Nontrivial (_root_.Localization S)] : Prime A :=
  comap (PointedMonoidLocalization.of S) closedPoint

/-- Localizing at that prime recovers the original localization: avoiding the
pulled-back nonunit ideal means precisely becoming a unit. -/
def localizationClosedEquiv [Nontrivial (_root_.Localization S)] :
    (localizationClosedPoint S).Localization ≃* _root_.Localization S := by
  let p := localizationClosedPoint S
  let f : p.Localization →*₀ _root_.Localization S :=
    PointedMonoidLocalization.lift p.complement (PointedMonoidLocalization.of S)
      (fun s => not_not.mp s.property)
  let g : _root_.Localization S →*₀ p.Localization :=
    PointedMonoidLocalization.lift S (PointedMonoidLocalization.of p.complement)
      (fun s => (Localization.monoidOf p.complement).map_units
        ⟨s, comap_localization_avoids S closedPoint s.property⟩)
  have hfg : f.comp g = MonoidWithZeroHom.id _ := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    dsimp only [MonoidWithZeroHom.comp_apply, MonoidWithZeroHom.id_apply, f, g]
    erw [PointedMonoidLocalization.lift_of, PointedMonoidLocalization.lift_of]
    rfl
  have hgf : g.comp f = MonoidWithZeroHom.id _ := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    dsimp only [MonoidWithZeroHom.comp_apply, MonoidWithZeroHom.id_apply, f, g]
    erw [PointedMonoidLocalization.lift_of, PointedMonoidLocalization.lift_of]
    rfl
  exact
    { toFun := f
      invFun := g
      left_inv := fun x => congrArg (fun h => h x) hgf
      right_inv := fun x => congrArg (fun h => h x) hfg
      map_mul' := f.map_mul }

@[simp] theorem localizationClosedEquiv_of [Nontrivial (_root_.Localization S)] (a : A) :
    localizationClosedEquiv S (PointedMonoidLocalization.of
      (localizationClosedPoint S).complement a) = PointedMonoidLocalization.of S a :=
  by
    unfold localizationClosedEquiv
    dsimp only [MulEquiv.coe_mk]
    exact PointedMonoidLocalization.lift_of (B := _root_.Localization S)
      (localizationClosedPoint S).complement (PointedMonoidLocalization.of S) _ a

/-- The closed point of a principal localization lies in the corresponding open. -/
theorem localizationClosedPoint_mem_principal (a : A)
    [Nontrivial (_root_.Localization (Submonoid.powers a))] :
    localizationClosedPoint (Submonoid.powers a) ∈ basicOpen a :=
  (principalHomeomorph a closedPoint).property

/-- Inside a principal open, its localized closed point has no smaller open
neighborhood. This transports the affine closed-point property. -/
theorem principal_subset_of_localizationClosedPoint_mem (a : A)
    [Nontrivial (_root_.Localization (Submonoid.powers a))]
    {W : Set (Prime A)} (hW : IsOpen W)
    (hp : localizationClosedPoint (Submonoid.powers a) ∈ W) : basicOpen a ⊆ W := by
  let e := principalHomeomorph a
  have hpre : IsOpen ((fun q => (e q).val) ⁻¹' W) :=
    hW.preimage (continuous_subtype_val.comp e.continuous_toFun)
  have hall : (fun q => (e q).val) ⁻¹' W = Set.univ :=
    open_eq_univ_of_closedPoint_mem hpre hp
  intro q hq
  have hmem : e (e.symm ⟨q, hq⟩) ∈ Subtype.val ⁻¹' W :=
    Set.eq_univ_iff_forall.mp hall (e.symm ⟨q, hq⟩)
  simpa using hmem

/-- An element becomes a unit at a prime exactly when it avoids that prime. -/
theorem isUnit_of_iff (p : Prime A) (a : A) :
    IsUnit (PointedMonoidLocalization.of p.complement a) ↔ a ∉ p := by
  constructor
  · intro h ha
    obtain ⟨s, hs, b, hb⟩ := (Localization.monoidOf p.complement).map_isUnit_iff.mp h
    apply hs
    rw [hb]
    simpa [mul_comm] using p.mul_mem' b a ha
  · intro ha
    exact (Localization.monoidOf p.complement).map_units ⟨a, ha⟩

/-- A fraction is a unit precisely when its numerator avoids the prime. -/
theorem isUnit_mk_iff (p : Prime A) (a : A) (s : p.complement) :
    IsUnit ((Localization.monoidOf p.complement).mk' a s) ↔ a ∉ p := by
  have hs := (Localization.monoidOf p.complement).map_units s
  have heq := (Localization.monoidOf p.complement).mk'_spec a s
  rw [← isUnit_of_iff p a]
  change IsUnit ((Localization.monoidOf p.complement).mk' a s) ↔
    IsUnit ((Localization.monoidOf p.complement) a)
  rw [← heq]
  exact ⟨fun h => h.mul hs, fun h => isUnit_of_mul_isUnit_left h⟩

/-- The map on prime localizations induced by any pointed map. -/
def primeMap {B : Type v} [CommMonoidWithZero B] (f : A →*₀ B) (q : Prime B) :
    (comap f q).Localization →*₀ q.Localization :=
  PointedMonoidLocalization.map (comap f q).complement f (fun _ h => h)

@[simp] theorem primeMap_of {B : Type v} [CommMonoidWithZero B]
    (f : A →*₀ B) (q : Prime B) (a : A) :
    primeMap f q (PointedMonoidLocalization.of (comap f q).complement a) =
      PointedMonoidLocalization.of q.complement (f a) :=
  PointedMonoidLocalization.map_of _ _ _ _

/-- Prime-localization maps reflect units, even for pointed maps killing elements. -/
instance primeMap_isLocalHom {B : Type v} [CommMonoidWithZero B]
    (f : A →*₀ B) (q : Prime B) : IsLocalHom (primeMap f q) where
  map_nonunit x hx := by
    obtain ⟨a, s, rfl⟩ := (Localization.monoidOf (comap f q).complement).mk'_surjective x
    apply (isUnit_mk_iff (comap f q) a s).mpr
    apply (isUnit_of_iff q (f a)).mp
    have heq := congrArg (primeMap f q)
      ((Localization.monoidOf (comap f q).complement).mk'_spec a s)
    change primeMap f q (_ * PointedMonoidLocalization.of (comap f q).complement s) =
      primeMap f q (PointedMonoidLocalization.of (comap f q).complement a) at heq
    rw [map_mul, primeMap_of f q a] at heq
    rw [← heq]
    exact hx.mul (((Localization.monoidOf (comap f q).complement).map_units s).map
      (primeMap f q))

@[simp] theorem primeMap_mk {B : Type v} [CommMonoidWithZero B]
    (f : A →*₀ B) (q : Prime B) (a : A) (s : (comap f q).complement) :
    primeMap f q ((Localization.monoidOf (comap f q).complement).mk' a s) =
      (Localization.monoidOf q.complement).mk' (f a) ⟨f s, s.property⟩ := by
  apply (Localization.monoidOf q.complement).eq_mk'_iff_mul_eq.mpr
  change primeMap f q _ * PointedMonoidLocalization.of q.complement (f s) =
    PointedMonoidLocalization.of q.complement (f a)
  rw [← primeMap_of f q s, ← map_mul]
  exact (congrArg (primeMap f q)
    ((Localization.monoidOf (comap f q).complement).mk'_spec a s)).trans (primeMap_of f q a)

/-- Localizing first at a denominator submonoid and then at a prime gives
the same monoid as localizing at its inverse-image prime. -/
def localizationPrimeEquiv (q : Prime (_root_.Localization S)) :
    (comap (PointedMonoidLocalization.of S) q).Localization ≃* q.Localization := by
  let p := comap (PointedMonoidLocalization.of S) q
  let f := primeMap (PointedMonoidLocalization.of S) q
  let g : _root_.Localization S →*₀ p.Localization :=
    PointedMonoidLocalization.lift S (PointedMonoidLocalization.of p.complement)
      (fun s => (Localization.monoidOf p.complement).map_units
        ⟨s, comap_localization_avoids S q s.property⟩)
  have hg (a : A) : g (PointedMonoidLocalization.of S a) =
      PointedMonoidLocalization.of p.complement a :=
    PointedMonoidLocalization.lift_of S _ _ a
  have hu (z : _root_.Localization S) (hz : z ∉ q) : IsUnit (g z) := by
    obtain ⟨a, s, rfl⟩ := (Localization.monoidOf S).mk'_surjective z
    have ha : a ∉ p := (mk_mem_iff S q a s).not.mp hz
    have heq := congrArg g ((Localization.monoidOf S).mk'_spec a s)
    change g (_ * PointedMonoidLocalization.of S s) = g (PointedMonoidLocalization.of S a) at heq
    rw [map_mul, hg a] at heq
    exact isUnit_of_mul_isUnit_left (heq.symm ▸ (isUnit_of_iff p a).mpr ha)
  let inv : q.Localization →*₀ p.Localization :=
    PointedMonoidLocalization.lift q.complement g (fun s => hu s s.property)
  have hfg : f.comp g = PointedMonoidLocalization.of q.complement := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    change f (g (PointedMonoidLocalization.of S a)) = _
    rw [hg]
    exact primeMap_of (PointedMonoidLocalization.of S) q a
  have hleft : inv.comp f = MonoidWithZeroHom.id _ := by
    apply PointedMonoidLocalization.hom_ext
    intro a
    change inv (f (PointedMonoidLocalization.of p.complement a)) = _
    rw [show f (PointedMonoidLocalization.of p.complement a) =
      PointedMonoidLocalization.of q.complement (PointedMonoidLocalization.of S a) from
        primeMap_of (PointedMonoidLocalization.of S) q a]
    exact (PointedMonoidLocalization.lift_of q.complement g _ _).trans (hg a)
  have hright : f.comp inv = MonoidWithZeroHom.id _ := by
    apply PointedMonoidLocalization.hom_ext
    intro z
    change f (inv (PointedMonoidLocalization.of q.complement z)) = _
    have hi : inv (PointedMonoidLocalization.of q.complement z) = g z :=
      PointedMonoidLocalization.lift_of q.complement g _ z
    rw [hi]
    exact congrArg (fun h => h z) hfg
  exact
    { toFun := f
      invFun := inv
      left_inv := fun x => congrArg (fun h => h x) hleft
      right_inv := fun x => congrArg (fun h => h x) hright
      map_mul' := f.map_mul }

@[simp] theorem localizationPrimeEquiv_apply (q : Prime (_root_.Localization S))
    (x : (comap (PointedMonoidLocalization.of S) q).Localization) :
    localizationPrimeEquiv S q x = primeMap (PointedMonoidLocalization.of S) q x := rfl

end PointedMonoidSpectrum
