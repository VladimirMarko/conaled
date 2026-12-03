import Applications.Matroid.FreeBand
import Applications.Matroid.Krasner

/-! Initial signed coefficients retain the difference between tract and band nullity. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients
universe u v

namespace SignedPairNull
variable {A : Type u} [CommMonoidWithZero A]

/-- Pointed and unit-scaled opposite pairs, without additive closure. -/
inductive Closure (ε : A) : Multiset A → Prop
  | empty : Closure ε 0
  | zero_cons {s} : Closure ε s → Closure ε (0 ::ₘ s)
  | zero_remove {s} : Closure ε (0 ::ₘ s) → Closure ε s
  | pair (a) : Closure ε (a ::ₘ ε*a ::ₘ 0)
  | scale (a : Aˣ) {s} : Closure ε s → Closure ε (s.map ((a : A) * ·))

variable {ε : A}
theorem nonzeroCount_le_two {s : Multiset A} (h : Closure ε s) : nonzeroCount s ≤ 2 := by
  classical
  induction h with
  | empty => simp
  | zero_cons _ ih => simpa [nonzeroCount_cons] using ih
  | zero_remove _ ih => simpa [nonzeroCount_cons] using ih
  | pair a => simp only [nonzeroCount_cons, nonzeroCount_zero]; split_ifs <;> omega
  | scale a _ ih =>
    rw [nonzeroCount_map _ (fun x => (a.isUnit.mul_right_eq_zero))]
    exact ih

theorem sum_eq_zero {R : Type v} [CommRing R] (e : A →*₀ R) (he : e ε = -1)
    {s : Multiset A} (h : Closure ε s) : (s.map e).sum = 0 := by
  induction h with
  | empty => simp
  | zero_cons _ ih => simpa using ih
  | zero_remove _ ih => simpa using ih
  | pair a => simp [he]
  | scale a _ ih =>
    simp only [Multiset.map_map, Function.comp_def, map_mul]
    rw [Multiset.sum_map_mul_left, ih, mul_zero]

theorem map_null {F : Type v} [CommGroupWithZero F] [NullRelation F] [Tract F]
    (e : A →*₀ F) (he : e ε = Tract.epsilon) {s : Multiset A} (h : Closure ε s) :
    IsNull (s.map e) := by
  induction h with
  | empty => exact null_empty
  | zero_cons _ ih => simpa using ih
  | zero_remove _ ih => simpa using ih
  | pair a =>
    change IsNull (e a ::ₘ e (ε*a) ::ₘ 0)
    rw [map_mul, he]
    exact Tract.null_pair (e a)
  | @scale a s _ ih =>
    have hi := Tract.scale (Units.map e.toMonoidHom a) ih
    change IsNull ((s.map e).map (e (a : A) * ·)) at hi
    simpa only [Multiset.map_map, Function.comp_def, map_mul] using hi
end SignedPairNull

namespace InitialTract
abbrev Carrier := WithZero ℤˣ
def epsilon : Carrier := ((-1 : ℤˣ) : Carrier)
def evaluation : Carrier →*₀ ℤ := WithZero.lift' (Units.coeHom ℤ)
@[simp] theorem evaluation_epsilon : evaluation epsilon = -1 := rfl

theorem cases_sign (a : Carrier) : a = 0 ∨ a = 1 ∨ a = epsilon := by
  induction a using WithZero.recZeroCoe with
  | zero => exact Or.inl rfl
  | coe a =>
    rcases Int.units_eq_one_or a with rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

instance : NullRelation Carrier := ⟨SignedPairNull.Closure epsilon⟩
@[simp] theorem null_iff (s : Multiset Carrier) : IsNull s ↔ SignedPairNull.Closure epsilon s := Iff.rfl
@[simp] theorem epsilon_ne_zero : epsilon ≠ 0 := WithZero.coe_ne_zero

instance : Tract Carrier where
  empty := SignedPairNull.Closure.empty
  zero_cons _ := ⟨SignedPairNull.Closure.zero_remove, SignedPairNull.Closure.zero_cons⟩
  one_not_null h := by
    have := SignedPairNull.sum_eq_zero evaluation evaluation_epsilon h
    simp at this
  scale a {_} h := SignedPairNull.Closure.scale a h
  unique_partner_one := by
    refine ⟨epsilon, ?_, ?_⟩
    · simpa only [null_iff, mul_one] using SignedPairNull.Closure.pair (ε := epsilon) 1
    · intro b hb
      have h := SignedPairNull.sum_eq_zero evaluation evaluation_epsilon hb
      rcases cases_sign b with rfl | rfl | rfl
      · simp at h
      · norm_num at h
      · rfl

@[simp] theorem tract_epsilon : Tract.epsilon (F := Carrier) = epsilon := by
  symm
  apply Tract.eq_epsilon
  simpa only [null_iff, mul_one] using SignedPairNull.Closure.pair (ε := epsilon) 1

theorem not_band : ¬ Band Carrier := by
  intro h
  let := h
  have hn := Band.add (Tract.null_one_epsilon (F := Carrier)) (Tract.null_one_epsilon (F := Carrier))
  have hc := SignedPairNull.nonzeroCount_le_two hn
  simp [nonzeroCount_cons, tract_epsilon] at hc
end InitialTract
end Applications.Matroid.Coefficients

namespace Applications.Matroid.Coefficients.InitialTract
variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

def signMap : ℤˣ →* F where
  toFun a := if a = 1 then 1 else Tract.epsilon
  map_one' := by simp
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp [Tract.epsilon_mul_self]

def evaluateMonoid : Carrier →*₀ F := WithZero.lift' signMap
@[simp] theorem evaluateMonoid_epsilon : evaluateMonoid (F := F) epsilon = Tract.epsilon := by
  change signMap (F := F) (-1) = Tract.epsilon
  simp [signMap]

def hom : Hom Carrier F where
  __ := evaluateMonoid
  map_null h := SignedPairNull.map_null evaluateMonoid evaluateMonoid_epsilon h

@[simp] theorem hom_epsilon : hom (F := F) epsilon = Tract.epsilon := evaluateMonoid_epsilon

theorem hom_unique (f : Hom Carrier F) : f = hom := by
  ext a
  rcases cases_sign a with rfl | rfl | rfl
  · simp
  · simp
  · have hf : f epsilon = Tract.epsilon := by
      rw [← tract_epsilon]
      exact f.map_epsilon
    exact hf.trans (hom_epsilon (F := F)).symm

def homEquiv : Hom Carrier F ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := hom
  left_inv f := (hom_unique f).symm
  right_inv a := by cases a; rfl

theorem hom_natural (f : Hom F G) : f.comp (hom (F := F)) = hom (F := G) := hom_unique _
end Applications.Matroid.Coefficients.InitialTract

namespace Applications.Matroid.Coefficients
namespace SignedPairNull
variable {A : Type*} [CommMonoidWithZero A] {ε : A}
/-- Adding additive closure to the pair-only rules gives the signed null ideal. -/
theorem toSignedNull {s : Multiset A} (h : Closure ε s) : SignedNull.Closure ε s := by
  induction h with
  | empty => exact .empty
  | zero_cons _ ih => exact .zero_cons ih
  | zero_remove _ ih => exact .zero_remove ih
  | pair a => exact .pair a
  | scale a _ ih => exact .scale (a : A) ih
end SignedPairNull

namespace SignedNull
variable {A C : Type*} [CommMonoidWithZero A] [CommMonoidWithZero C] {ε : A} {δ : C}

theorem map_closure (f : A →*₀ C) (hf : f ε = δ) {s : Multiset A} (h : Closure ε s) :
    Closure δ (s.map f) := by
  induction h with
  | empty => exact .empty
  | zero_cons _ ih => simpa using Closure.zero_cons ih
  | zero_remove _ ih =>
    apply Closure.zero_remove
    simpa using ih
  | pair a => simpa [hf] using Closure.pair (ε := δ) (f a)
  | add _ _ ih ik => simpa only [Multiset.map_add] using Closure.add ih ik
  | scale a _ ih =>
    simpa only [Multiset.map_map, Function.comp_def, map_mul] using Closure.scale (f a) ih
end SignedNull

namespace InitialBand
abbrev Carrier := FreeBand.Carrier PEmpty.{1}
abbrev epsilon : Carrier := FreeBand.epsilon PEmpty

variable {B C : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]
  [CommMonoidWithZero C] [NullRelation C] [Band C]

def hom : Hom Carrier B := FreeBand.evaluate PEmpty.elim

theorem hom_unique (f : Hom Carrier B) : f = hom := by
  apply FreeBand.hom_ext
  intro i
  exact i.elim

def homEquiv : Hom Carrier B ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := hom
  left_inv f := (hom_unique f).symm
  right_inv a := by cases a; rfl

theorem hom_natural (f : Hom B C) : f.comp (hom (B := B)) = hom (B := C) := hom_unique _

def fromTractMonoid : InitialTract.Carrier →*₀ Carrier := WithZero.map'
  { toFun := fun a => (a,1)
    map_one' := rfl
    map_mul' _ _ := by simp }

def toTractMonoid : Carrier →*₀ InitialTract.Carrier := WithZero.map' (MonoidHom.fst _ _)

@[simp] theorem toTract_fromTract (a : InitialTract.Carrier) :
    toTractMonoid (fromTractMonoid a) = a := by
  induction a using WithZero.recZeroCoe <;> rfl

@[simp] theorem fromTract_toTract (a : Carrier) :
    fromTractMonoid (toTractMonoid a) = a := by
  induction a using WithZero.recZeroCoe with
  | zero => rfl
  | coe a =>
    apply congrArg (fun x : ℤˣ × Multiplicative (PEmpty →₀ ℕ) => (x : Carrier))
    exact Prod.ext rfl (Subsingleton.elim _ _)

/-- Additive completion changes null relations, not the three coefficient values. -/
def coeffEquiv : InitialTract.Carrier ≃* Carrier where
  toFun := fromTractMonoid
  invFun := toTractMonoid
  left_inv := toTract_fromTract
  right_inv := fromTract_toTract
  map_mul' := fromTractMonoid.map_mul

@[simp] theorem fromTract_epsilon : fromTractMonoid InitialTract.epsilon = epsilon := rfl
@[simp] theorem toTract_epsilon : toTractMonoid epsilon = InitialTract.epsilon := rfl

def fromTract : Hom InitialTract.Carrier Carrier where
  __ := fromTractMonoid
  map_null h := SignedNull.map_closure fromTractMonoid fromTract_epsilon (SignedPairNull.toSignedNull h)

/-- The initial band's null sums are exactly the additive signed-pair closure. -/
theorem null_map_iff (s : Multiset InitialTract.Carrier) :
    IsNull (s.map fromTractMonoid) ↔ SignedNull.Closure InitialTract.epsilon s := by
  constructor
  · intro h
    have hh := SignedNull.map_closure toTractMonoid toTract_epsilon h
    simpa only [Multiset.map_map, Function.comp_def, toTract_fromTract, Multiset.map_id'] using hh
  · exact SignedNull.map_closure fromTractMonoid fromTract_epsilon

theorem cases_sign (a : Carrier) : a = 0 ∨ a = 1 ∨ a = epsilon := by
  have h := InitialTract.cases_sign (toTractMonoid a)
  rcases h with h | h | h
  · left; simpa using congrArg fromTractMonoid h
  · right; left; simpa using congrArg fromTractMonoid h
  · right; right; simpa using congrArg fromTractMonoid h
end InitialBand
end Applications.Matroid.Coefficients
