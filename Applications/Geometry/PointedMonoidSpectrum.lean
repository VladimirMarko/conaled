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
