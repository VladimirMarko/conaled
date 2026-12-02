import Mathlib.Algebra.GroupWithZero.Hom
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

/-! # Finite null relations for matroid coefficients

One null predicate is shared by the band and tract laws. Formal sums retain
multiplicity; their zero summands are ignored by nullity. Bands require additive
closure, while tracts do not. See Baker–Bowler, 1709.09707v2, §1.1, and
Baker–Jin–Lorscheid, 2402.09612v2, §1.1.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Applications.Matroid.Coefficients

/-- Nullity of a finite formal sum, before imposing any coefficient laws. -/
class NullRelation (F : Type*) where
  IsNull : Multiset F → Prop

export NullRelation (IsNull)

/-- The common pointed-sum laws. -/
class NullLaws (F : Type*) [Zero F] [NullRelation F] : Prop where
  empty : IsNull (0 : Multiset F)
  zero_cons (s : Multiset F) : IsNull (0 ::ₘ s) ↔ IsNull s

/-- Bands have a null ideal and unique additive partners. -/
class Band (F : Type*) [CommMonoidWithZero F] [NullRelation F]
    : Prop extends NullLaws F where
  add {s t : Multiset F} : IsNull s → IsNull t → IsNull (s + t)
  scale (a : F) {s : Multiset F} : IsNull s → IsNull (s.map (a * ·))
  unique_partner (a : F) : ∃! b, IsNull (a ::ₘ b ::ₘ 0 : Multiset F)

/-- An idyll is a band whose nonzero multiplicative elements are invertible.
The carrier's `CommGroupWithZero` instance also supplies nontriviality. -/
abbrev Idyll (F : Type*) [CommGroupWithZero F] [NullRelation F] := Band F

/-- Tracts only require unit-scaling closure, not addition of null sums. -/
class Tract (F : Type*) [CommGroupWithZero F] [NullRelation F]
    : Prop extends NullLaws F where
  one_not_null : ¬ IsNull (1 ::ₘ 0 : Multiset F)
  scale (a : Fˣ) {s : Multiset F} : IsNull s → IsNull (s.map ((a : F) * ·))
  unique_partner_one : ∃! b, IsNull (1 ::ₘ b ::ₘ 0 : Multiset F)

section Null
variable {F : Type*} [Zero F] [NullRelation F] [NullLaws F]

@[simp] theorem null_empty : IsNull (0 : Multiset F) := NullLaws.empty
@[simp] theorem null_zero_cons (s : Multiset F) : IsNull (0 ::ₘ s) ↔ IsNull s :=
  NullLaws.zero_cons s

@[simp] theorem null_zero : IsNull ((0 : F) ::ₘ 0 : Multiset F) :=
  (null_zero_cons 0).2 null_empty

/-- Finite indexed nullity counts repeated values separately. -/
def NullFamily {ι : Type*} [Fintype ι] (f : ι → F) : Prop :=
  IsNull (Finset.univ.val.map f)

omit [Zero F] [NullLaws F] in
theorem nullFamily_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (f : κ → F) : NullFamily (f ∘ e) ↔ NullFamily f := by
  unfold NullFamily
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

@[simp] theorem null_replicate_zero (n : ℕ) : IsNull (Multiset.replicate n (0 : F)) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [Multiset.replicate_succ] using ih

@[simp] theorem nullFamily_zero {ι : Type*} [Fintype ι] :
    NullFamily (fun _ : ι => (0 : F)) := by simp [NullFamily]
end Null

namespace Band
variable {F : Type*} [CommMonoidWithZero F] [NullRelation F] [Band F]

/-- Negation is determined by nullity, rather than supplied separately. -/
noncomputable def negative (a : F) : F := Classical.choose (unique_partner a)

theorem null_pair (a : F) : IsNull (a ::ₘ negative a ::ₘ 0 : Multiset F) :=
  (Classical.choose_spec (unique_partner a)).1

theorem eq_negative {a b : F} (h : IsNull (a ::ₘ b ::ₘ 0 : Multiset F)) : b = negative a :=
  (Classical.choose_spec (unique_partner a)).2 b h

@[simp] theorem negative_zero : negative (0 : F) = 0 := by
  exact (eq_negative (by simp only [null_zero_cons, null_empty] : IsNull ((0 : F) ::ₘ 0 ::ₘ 0 : Multiset F))).symm

@[simp] theorem negative_negative (a : F) : negative (negative a) = a := by
  apply Eq.symm
  apply eq_negative
  rw [Multiset.cons_swap]
  exact null_pair a

 theorem negative_eq_mul (a : F) : negative a = a * negative 1 := by
  apply Eq.symm
  apply eq_negative
  simpa using scale a (null_pair (1 : F))

 theorem negative_one_mul_self : negative (1 : F) * negative 1 = 1 := by
  rw [← negative_eq_mul, negative_negative]

@[simp] theorem null_singleton_iff (a : F) : IsNull (a ::ₘ 0 : Multiset F) ↔ a = 0 := by
  constructor
  · intro h
    have := eq_negative ((null_zero_cons _).2 h)
    simpa using this
  · rintro rfl
    exact null_zero

end Band

section Idyll
variable (F : Type*) [CommGroupWithZero F] [NullRelation F] [Band F]

/-- A band on a field-like multiplicative carrier supplies the tract laws. -/
theorem tractOfBand : Tract F where
  empty := null_empty
  zero_cons := null_zero_cons
  one_not_null := by
    rw [Band.null_singleton_iff]
    exact one_ne_zero
  scale a := Band.scale (a : F)
  unique_partner_one := Band.unique_partner 1
end Idyll

namespace Tract
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

noncomputable def epsilon : F := Classical.choose (unique_partner_one (F := F))

theorem null_one_epsilon : IsNull ((1 : F) ::ₘ epsilon ::ₘ 0 : Multiset F) :=
  (Classical.choose_spec (unique_partner_one (F := F))).1

theorem eq_epsilon {a : F} (h : IsNull (1 ::ₘ a ::ₘ 0 : Multiset F)) : a = epsilon :=
  (Classical.choose_spec (unique_partner_one (F := F))).2 a h

 theorem epsilon_ne_zero : epsilon (F := F) ≠ 0 := by
  intro h
  have hn := null_one_epsilon (F := F)
  rw [h, Multiset.cons_swap, null_zero_cons] at hn
  exact one_not_null hn

 theorem scale_iff (a : Fˣ) (s : Multiset F) :
    IsNull (s.map ((a : F) * ·)) ↔ IsNull s := by
  constructor
  · intro h
    have h' := scale a⁻¹ h
    simpa [Multiset.map_map, Function.comp_def, ← mul_assoc] using h'
  · exact scale a

 theorem null_singleton_iff (a : F) : IsNull (a ::ₘ 0 : Multiset F) ↔ a = 0 := by
  constructor
  · intro h
    by_contra ha
    have h' := scale (Units.mk0 a ha)⁻¹ h
    have : IsNull ((1 : F) ::ₘ 0 : Multiset F) := by simpa [ha] using h'
    exact one_not_null this
  · rintro rfl
    exact null_zero

 theorem epsilon_mul_self : epsilon (F := F) * epsilon = 1 := by
  have h := scale (Units.mk0 epsilon epsilon_ne_zero)⁻¹ (null_one_epsilon (F := F))
  have he : (epsilon (F := F))⁻¹ = epsilon := by
    apply eq_epsilon
    rw [Multiset.cons_swap]
    simpa only [Multiset.map_cons, Multiset.map_zero, Units.val_inv_eq_inv_val,
      Units.val_mk0, mul_one, inv_mul_cancel₀ epsilon_ne_zero] using h
  calc
    epsilon * epsilon = epsilon * epsilon⁻¹ := congrArg (epsilon * ·) he.symm
    _ = 1 := mul_inv_cancel₀ epsilon_ne_zero

 theorem null_pair (a : F) : IsNull (a ::ₘ epsilon * a ::ₘ 0 : Multiset F) := by
  by_cases ha : a = 0
  · simp only [ha, mul_zero, null_zero_cons, null_empty]
  · simpa [mul_comm] using scale (Units.mk0 a ha) (null_one_epsilon (F := F))

end Tract

/-- A multiplicative coefficient map preserving all finite null relations. -/
structure Hom (F G : Type*) [MulZeroOneClass F] [MulZeroOneClass G]
    [NullRelation F] [NullRelation G] extends F →*₀ G where
  map_null {s : Multiset F} : IsNull s → IsNull (s.map toFun)

namespace Hom
variable {F G H : Type*} [MulZeroOneClass F] [MulZeroOneClass G] [MulZeroOneClass H]
  [NullRelation F] [NullRelation G] [NullRelation H]

instance : CoeFun (Hom F G) (fun _ => F → G) := ⟨fun f => f.toMonoidWithZeroHom⟩

@[simp] theorem map_zero (f : Hom F G) : f 0 = 0 := f.toMonoidWithZeroHom.map_zero
@[simp] theorem map_one (f : Hom F G) : f 1 = 1 := f.toMonoidWithZeroHom.map_one
@[simp] theorem map_mul (f : Hom F G) (a b : F) : f (a*b) = f a * f b :=
  f.toMonoidWithZeroHom.map_mul a b

@[ext] theorem ext {f g : Hom F G} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g
  congr 1
  exact MonoidWithZeroHom.ext h

 def id (F : Type*) [MulZeroOneClass F] [NullRelation F] : Hom F F where
  toMonoidWithZeroHom := MonoidWithZeroHom.id F
  map_null h := by simpa using h

 def comp (g : Hom G H) (f : Hom F G) : Hom F H where
  toMonoidWithZeroHom := g.toMonoidWithZeroHom.comp f.toMonoidWithZeroHom
  map_null h := by
    simpa [Multiset.map_map] using g.map_null (f.map_null h)

@[simp] theorem id_apply (x : F) : id F x = x := rfl
@[simp] theorem comp_apply (g : Hom G H) (f : Hom F G) (x : F) : g.comp f x = g (f x) := rfl
theorem comp_assoc {K : Type*} [MulZeroOneClass K] [NullRelation K]
    (h : Hom H K) (g : Hom G H) (f : Hom F G) : (h.comp g).comp f = h.comp (g.comp f) := by
  ext; rfl

@[simp] theorem comp_id (f : Hom F G) : f.comp (id F) = f := by ext; rfl
@[simp] theorem id_comp (f : Hom F G) : (id G).comp f = f := by ext; rfl

 theorem map_family [NullLaws F] [NullLaws G]
    (f : Hom F G) {ι : Type*} [Fintype ι] {x : ι → F} (h : NullFamily x) :
    NullFamily (f ∘ x) := by
  simpa [NullFamily, Multiset.map_map] using f.map_null h
end Hom

section FieldLikeMaps
variable {F G : Type*} [CommGroupWithZero F] [CommGroupWithZero G]
    [NullRelation F] [NullRelation G]

@[simp] theorem Hom.map_pow (f : Hom F G) (a : F) (n : ℕ) :
    f (a ^ n) = (f a) ^ n := _root_.map_pow f.toMonoidWithZeroHom a n

@[simp] theorem Hom.map_eq_zero_iff (f : Hom F G) (a : F) : f a = 0 ↔ a = 0 :=
  by
    constructor
    · intro h
      by_contra ha
      have he := f.map_mul a a⁻¹
      rw [mul_inv_cancel₀ ha, f.map_one, h, zero_mul] at he
      exact one_ne_zero he
    · rintro rfl; exact f.map_zero

 theorem Hom.map_epsilon [Tract F] [Tract G] (f : Hom F G) :
    f Tract.epsilon = Tract.epsilon := by
  apply Tract.eq_epsilon
  simpa using f.map_null (Tract.null_one_epsilon (F := F))
end FieldLikeMaps

section Ring
variable (R : Type*) [CommRing R]

/-- Ordinary ring coefficients retain precisely the sums evaluating to zero. -/
instance ringNullRelation : NullRelation R := ⟨fun s => s.sum = 0⟩

@[simp] theorem ring_null_iff (s : Multiset R) : IsNull s ↔ s.sum = 0 := Iff.rfl

instance ringBand : Band R where
  empty := by simp
  zero_cons s := by simp
  add hs ht := by simpa using congrArg₂ (· + ·) hs ht
  scale a {s} hs := by
    change (s.map (a * ·)).sum = 0
    have he : (s.map (a * ·)).sum = a * s.sum := by
      simpa using (Multiset.sum_map_mul_left (s := s) (f := fun x : R => x) (a := a))
    rw [he, (ring_null_iff R s).mp hs, mul_zero]
  unique_partner a := by
    refine ⟨-a, ?_, ?_⟩
    · simp
    · intro b h
      have hab : a + b = 0 := by simpa using h
      exact eq_neg_of_add_eq_zero_right hab

@[simp] theorem ring_negative (a : R) : Band.negative a = -a := by
  exact (Band.eq_negative (by simp : IsNull (a ::ₘ -a ::ₘ 0 : Multiset R))).symm
end Ring

section Field
variable (F : Type*) [Field F]
instance fieldTract : Tract F := tractOfBand F

@[simp] theorem field_epsilon : Tract.epsilon (F := F) = -1 := by
  apply Eq.symm
  apply Tract.eq_epsilon
  simp
end Field

section Support
variable {F G : Type*} [Zero F] [Zero G]

/-- Number of nonzero summands, retaining multiplicities. -/
noncomputable def nonzeroCount (s : Multiset F) : ℕ := by
  classical
  exact s.countP (· ≠ 0)

@[simp] theorem nonzeroCount_zero : nonzeroCount (0 : Multiset F) = 0 := rfl

 theorem nonzeroCount_cons [DecidableEq F] (a : F) (s : Multiset F) :
    nonzeroCount (a ::ₘ s) = nonzeroCount s + if a = 0 then 0 else 1 := by
  classical
  by_cases h : a = 0 <;> simp [nonzeroCount, h]

@[simp] theorem nonzeroCount_singleton [DecidableEq F] (a : F) :
    nonzeroCount ({a} : Multiset F) = if a = 0 then 0 else 1 := by
  exact (nonzeroCount_cons a 0).trans (zero_add _)

omit [Zero F] in
@[simp] theorem nonzeroCount_zero_map (s : Multiset F) :
    nonzeroCount (s.map (fun _ => (0 : G))) = 0 := by
  classical
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    rw [Multiset.map_cons, nonzeroCount_cons, ih]
    simp

@[simp] theorem nonzeroCount_add (s t : Multiset F) :
    nonzeroCount (s+t) = nonzeroCount s + nonzeroCount t := by
  classical
  exact Multiset.countP_add _ _ _

 theorem nonzeroCount_map (f : F → G) (hf : ∀ a, f a = 0 ↔ a = 0) (s : Multiset F) :
    nonzeroCount (s.map f) = nonzeroCount s := by
  classical
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => simp only [Multiset.map_cons, nonzeroCount_cons, hf, ih]

 theorem nonzeroCount_eq_zero (s : Multiset F) :
    nonzeroCount s = 0 ↔ ∀ a ∈ s, a = 0 := by
  classical
  simp [nonzeroCount, Multiset.countP_eq_zero]
end Support

section NullSupport
variable {F : Type*} [Zero F] [NullRelation F] [NullLaws F]

 theorem null_cons_all_zero (a : F) (s : Multiset F) (hs : ∀ b ∈ s, b = 0) :
    IsNull (a ::ₘ s) ↔ IsNull (a ::ₘ 0) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons b s ih =>
    have hb : b = 0 := hs b (by simp)
    subst b
    rw [Multiset.cons_swap, null_zero_cons]
    exact ih (fun c hc => hs c (by simp [hc]))
end NullSupport

namespace Tract
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

/-- A null sum cannot have exactly one nonzero summand. -/
theorem nonzeroCount_ne_one (s : Multiset F) (hs : IsNull s) : nonzeroCount s ≠ 1 := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a = 0
    · subst a
      rw [null_zero_cons] at hs
      simpa [nonzeroCount_cons] using ih hs
    · intro hc
      have hz : nonzeroCount s = 0 := by
        simpa [nonzeroCount_cons, ha] using hc
      have hn := (null_cons_all_zero a s ((nonzeroCount_eq_zero s).mp hz)).mp hs
      exact ha ((null_singleton_iff a).mp hn)
/-- A nonzero term in a null family has a second nonzero term at a distinct index. -/
theorem exists_other_nonzero {ι : Type*} [Fintype ι] {f : ι → F}
    (hf : NullFamily f) (i : ι) (hi : f i ≠ 0) : ∃ j, j ≠ i ∧ f j ≠ 0 := by
  classical
  by_contra hn
  have ho : ∀ j, j ≠ i → f j = 0 := by simpa only [not_exists, not_and, not_not] using hn
  have he : Finset.univ.filter (fun j => f j ≠ 0) = {i} := by
    ext j
    by_cases hj : j = i
    · simp [hj, hi]
    · simp [hj, ho j hj]
  apply nonzeroCount_ne_one _ hf
  unfold nonzeroCount
  rw [Multiset.countP_map]
  change (Finset.univ.filter (fun j => f j ≠ 0)).card = 1
  rw [he]
  rfl
end Tract

end Applications.Matroid.Coefficients

namespace Applications.Matroid.Coefficients.Hom
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Ring homomorphisms preserve the finite null sums defined by evaluation to zero. -/
def ofRingHom (f : R →+* S) : Hom R S where
  toMonoidWithZeroHom := f.toMonoidWithZeroHom
  map_null {s} hs := by
    change (s.map f).sum = 0
    rw [← map_multiset_sum f, (ring_null_iff R s).mp hs, f.map_zero]

@[simp] theorem ofRingHom_apply (f : R →+* S) (x : R) : ofRingHom f x = f x := rfl

@[simp] theorem ofRingHom_id : ofRingHom (RingHom.id R) = Hom.id R := by ext; rfl

@[simp] theorem ofRingHom_comp (g : S →+* T) (f : R →+* S) :
    ofRingHom (g.comp f) = (ofRingHom g).comp (ofRingHom f) := by ext; rfl
end Applications.Matroid.Coefficients.Hom

namespace Applications.Matroid.Coefficients.Hom
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
/-- Null pairs force preservation of the ordinary ring negative. -/
@[simp] theorem map_neg (f : Hom R S) (a : R) : f (-a) = -f a := by
  have h := f.map_null (show IsNull (a ::ₘ -a ::ₘ 0 : Multiset R) by simp)
  have h' : f a + f (-a) = 0 := by simpa using h
  exact eq_neg_of_add_eq_zero_right h'
/-- The null triple a,b,−(a+b) forces additivity. -/
@[simp] theorem map_add (f : Hom R S) (a b : R) : f (a+b) = f a + f b := by
  have h := f.map_null (show IsNull (a ::ₘ b ::ₘ -(a+b) ::ₘ 0 : Multiset R) by
    simp [← add_assoc])
  change f a + (f b + (f (-(a+b)) + 0)) = 0 at h
  rw [map_neg] at h
  have h' : f a + f b - f (a+b) = 0 := by simpa only [add_zero, ← add_assoc, sub_eq_add_neg] using h
  exact (sub_eq_zero.mp h').symm

/-- Recover an ordinary ring map from null preservation, with no extra hypotheses. -/
def toRingHom (f : Hom R S) : R →+* S :=
  { f.toMonoidWithZeroHom with map_add' := f.map_add }
@[simp] theorem toRingHom_apply (f : Hom R S) (a : R) : f.toRingHom a = f a := rfl
@[simp] theorem ofRingHom_toRingHom (f : Hom R S) : ofRingHom f.toRingHom = f := by ext; rfl
@[simp] theorem toRingHom_ofRingHom (f : R →+* S) : (ofRingHom f).toRingHom = f := by ext; rfl
/-- Ordinary rings embed fully faithfully into finite-null coefficient objects. -/
def ringHomEquiv : Hom R S ≃ (R →+* S) where
  toFun := toRingHom
  invFun := ofRingHom
  left_inv := ofRingHom_toRingHom
  right_inv := toRingHom_ofRingHom
end Applications.Matroid.Coefficients.Hom

namespace Applications.Matroid.Coefficients.Hom
variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

@[simp] theorem toRingHom_id : (Hom.id R).toRingHom = RingHom.id R := by ext; rfl

@[simp] theorem toRingHom_comp (g : Hom S T) (f : Hom R S) :
    (g.comp f).toRingHom = g.toRingHom.comp f.toRingHom := by ext; rfl

/-- Conversion commutes with ordinary ring maps on either side. -/
theorem toRingHom_natural {U : Type*} [CommRing U]
    (a : R →+* S) (f : Hom S T) (b : T →+* U) :
    ((ofRingHom b).comp (f.comp (ofRingHom a))).toRingHom =
      b.comp (f.toRingHom.comp a) := by ext; rfl
end Applications.Matroid.Coefficients.Hom
