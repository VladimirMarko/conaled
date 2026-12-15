import Applications.Matroid.InitialCoefficients
import Applications.Matroid.PositiveBlueprint
import Applications.Matroid.FourPointTract

/-! # A tract representing nonzero pairs with a null complement relation -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FourPoint.Universal
open Coefficients Multiplicative

abbrev Monomial := ℤˣ × Multiplicative ℤ × Multiplicative ℤ
abbrev Carrier := WithZero Monomial

def ε : Carrier := ((-1, 1, 1) : Monomial)
def X : Carrier := ((1, ofAdd 1, 1) : Monomial)
def Y : Carrier := ((1, 1, ofAdd 1) : Monomial)

@[simp] theorem ε_ne_zero : ε ≠ 0 := WithZero.coe_ne_zero
@[simp] theorem X_ne_zero : X ≠ 0 := WithZero.coe_ne_zero
@[simp] theorem Y_ne_zero : Y ≠ 0 := WithZero.coe_ne_zero

theorem ε_mul_self : ε * ε = 1 := by
  rw [ε, ← WithZero.coe_mul, ← WithZero.coe_one]
  simp
  rfl

/-- Exactly the empty sum, opposite pairs and multiples of the distinguished triple,
after deleting zero summands. -/
def relations (s : Multiset Carrier) : Prop :=
  s = 0 ∨ ∃ a : Carrier, a ≠ 0 ∧
    (s = a ::ₘ ε*a ::ₘ 0 ∨ s = a*X ::ₘ a*Y ::ₘ a*ε ::ₘ 0)

instance : NullRelation Carrier := ⟨fun s ↦ relations (s.filter (· ≠ 0))⟩

theorem null_iff (s : Multiset Carrier) :
    IsNull s ↔ relations (s.filter (· ≠ 0)) := Iff.rfl

private theorem one_not_null : ¬ IsNull (1 ::ₘ 0 : Multiset Carrier) := by
  rw [null_iff]
  simp [-Multiset.cons_zero, relations]
  intro a _
  constructor <;> intro h <;> simpa using congrArg Multiset.card h

private theorem partner {b : Carrier} (h : IsNull (1 ::ₘ b ::ₘ 0)) : b = ε := by
  by_cases hb : b = 0
  · subst b
    apply False.elim
    apply one_not_null
    simpa [null_iff, -Multiset.cons_zero] using h
  rw [null_iff] at h
  simp [hb, -Multiset.cons_zero] at h
  rcases h with h | ⟨a, _, h | h⟩
  · simp at h
  · have hm : (1 : Carrier) ∈ a ::ₘ ε*a ::ₘ 0 := h ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hm
    rcases hm with rfl | he
    · simpa using h
    · rw [← he, Multiset.cons_swap a] at h
      have ha := congrArg (ε * ·) he
      rw [mul_one, ← mul_assoc, ε_mul_self, one_mul] at ha
      simpa [ha] using h
  · have := congrArg Multiset.card h
    simp at this

instance : Tract Carrier where
  empty := Or.inl rfl
  zero_cons s := by simp [null_iff]
  one_not_null := one_not_null
  unique_partner_one := by
    refine ⟨ε, ?_, fun _ h ↦ partner h⟩
    change IsNull ((1 : Carrier) ::ₘ ε ::ₘ 0)
    rw [null_iff]
    exact Or.inr ⟨1, one_ne_zero, Or.inl (by simp [-Multiset.cons_zero])⟩
  scale u s h := by
    rw [null_iff, Multiset.filter_map]
    simp only [Function.comp_def, ne_eq, mul_eq_zero, u.ne_zero, false_or]
    rw [null_iff] at h
    rcases h with h | ⟨a, ha, h⟩
    · exact Or.inl (by rw [h, Multiset.map_zero])
    refine Or.inr ⟨u*a, mul_ne_zero u.ne_zero ha, ?_⟩
    rcases h with h | h
    · left
      rw [h]
      simp [mul_left_comm]
    · right
      rw [h]
      simp [mul_assoc]

@[simp] theorem tract_epsilon : Tract.epsilon (F := Carrier) = ε :=
  partner Tract.null_one_epsilon

def generators : NullPair Carrier :=
  ⟨(X,Y), X_ne_zero, Y_ne_zero, by
    rw [tract_epsilon, null_iff]
    exact Or.inr ⟨1, one_ne_zero, Or.inr (by simp [-Multiset.cons_zero])⟩⟩

variable {F G : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]

/-- Send the formal monomial ±X^m Y^n to the corresponding product. -/
def evaluate (z : NullPair F) : Monomial →* F where
  toFun u := InitialTract.signMap u.1 * z.val.1 ^ u.2.1.toAdd * z.val.2 ^ u.2.2.toAdd
  map_one' := by simp
  map_mul' a b := by
    simp only [Prod.fst_mul, Prod.snd_mul, map_mul, toAdd_mul,
      zpow_add₀ z.property.1, zpow_add₀ z.property.2.1]
    ac_rfl

def lift (z : NullPair F) : Carrier →*₀ F := WithZero.lift' (evaluate z)

@[simp] theorem lift_X (z : NullPair F) : lift z X = z.val.1 := by
  simp [lift, X, evaluate]

@[simp] theorem lift_Y (z : NullPair F) : lift z Y = z.val.2 := by
  simp [lift, Y, evaluate]

@[simp] theorem lift_ε (z : NullPair F) : lift z ε = Tract.epsilon := by
  simp [lift, ε, evaluate, InitialTract.signMap]

def specialize (z : NullPair F) : Hom Carrier F where
  __ := lift z
  map_null {s} hs := by
    classical
    change IsNull (s.map (lift z))
    apply (null_filter _).mp
    rw [Multiset.filter_map]
    simp only [Function.comp_def, ne_eq, map_eq_zero]
    rw [null_iff] at hs
    rcases hs with h | ⟨a, ha, h | h⟩
    · rw [h, Multiset.map_zero]
      exact null_empty
    · rw [h]
      simpa [mul_comm] using Tract.null_pair (lift z a)
    · rw [h]
      have hu := Tract.scale (Units.mk0 (lift z a) (by simp [ha])) z.property.2.2
      simpa using hu

def read (f : Hom Carrier F) : NullPair F := NullPair.map f generators

@[simp] theorem read_specialize (z : NullPair F) : read (specialize z) = z :=
  Subtype.ext (Prod.ext (lift_X z) (lift_Y z))

private theorem monomial (a : ℤˣ) (m n : Multiplicative ℤ) :
    ((a,m,n) : Monomial) = (a,1,1) * ((1, ofAdd 1, 1) : Monomial) ^ m.toAdd *
      ((1, 1, ofAdd 1) : Monomial) ^ n.toAdd := by
  ext <;> simp

theorem hom_ext {f g : Hom Carrier F} (hx : f X = g X) (hy : f Y = g Y) : f = g := by
  ext u
  induction u using WithZero.recZeroCoe with
  | zero => simp
  | coe u =>
    obtain ⟨a,m,n⟩ := u
    have ha : f ((a,1,1) : Monomial) = g ((a,1,1) : Monomial) := by
      rcases Int.units_eq_one_or a with rfl | rfl
      · exact f.map_one.trans g.map_one.symm
      · change f ε = g ε
        rw [← tract_epsilon, f.map_epsilon, g.map_epsilon]
    rw [monomial a m n, WithZero.coe_mul, WithZero.coe_mul, WithZero.coe_zpow, WithZero.coe_zpow]
    change f (_ * X ^ m.toAdd * Y ^ n.toAdd) = g (_ * X ^ m.toAdd * Y ^ n.toAdd)
    simp only [Hom.map_mul, ha]
    rw [map_zpow₀, map_zpow₀, map_zpow₀, map_zpow₀, hx, hy]

def pairEquiv : Hom Carrier F ≃ NullPair F where
  toFun := read
  invFun := specialize
  left_inv f := hom_ext (lift_X (read f)) (lift_Y (read f))
  right_inv := read_specialize

theorem natural (g : Hom F G) (f : Hom Carrier F) :
    pairEquiv (g.comp f) = NullPair.map g (pairEquiv f) := rfl

end Applications.Matroid.FourPoint.Universal
