import Applications.Matroid.Coefficients
import Applications.Geometry.PointedMonoidAlgebra
/-! # Universal rings of finite-null coefficient objects

The existing contracted integral monoid algebra is quotiented by the ideal
of actual null equations. Its universal property is proved for arbitrary null
predicates; bands are a special case. Ordinary rings recover naturally because
null-preserving maps between ring instances are additive.
-/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.UniversalRing
variable (B : Type*) [CommMonoidWithZero B] [NullRelation B]
/-- The ideal of finite null equations in the contracted integral monoid algebra. -/
def nullIdeal : Ideal (PointedMonoidAlgebra.Extension B) :=
  Ideal.span {x | ∃ s : Multiset B, IsNull s ∧ x = (s.map (PointedMonoidAlgebra.unit B)).sum}
/-- Integral ring extension imposing every finite null equation. -/
abbrev Extension := PointedMonoidAlgebra.Extension B ⧸ nullIdeal B

/-- The universal coefficient map; it need not be injective. -/
def unit : Hom B (Extension B) where
  toMonoidWithZeroHom := (Ideal.Quotient.mk (nullIdeal B)).toMonoidWithZeroHom.comp
    (PointedMonoidAlgebra.unit B)
  map_null {s} hs := by
    change (s.map (fun b => Ideal.Quotient.mk (nullIdeal B) (PointedMonoidAlgebra.unit B b))).sum = 0
    change (s.map ((Ideal.Quotient.mk (nullIdeal B)) ∘ (PointedMonoidAlgebra.unit B))).sum = 0
    rw [← Multiset.map_map, ← map_multiset_sum]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span ⟨s,hs,rfl⟩
variable {B} {R : Type*} [CommRing R]
/-- Extend a coefficient map into a ring through the null-equation quotient. -/
def lift (f : Hom B R) : Extension B →+* R :=
  Ideal.Quotient.lift (nullIdeal B) (PointedMonoidAlgebra.lift f.toMonoidWithZeroHom) (by
    change nullIdeal B ≤ RingHom.ker (PointedMonoidAlgebra.lift f.toMonoidWithZeroHom)
    apply Ideal.span_le.mpr
    rintro x ⟨s,hs,rfl⟩
    change PointedMonoidAlgebra.lift f.toMonoidWithZeroHom
      (s.map (PointedMonoidAlgebra.unit B)).sum = 0
    rw [map_multiset_sum, Multiset.map_map]
    simp only [Function.comp_def, PointedMonoidAlgebra.lift_unit]
    exact f.map_null hs)
@[simp] theorem lift_unit (f : Hom B R) (b : B) : lift f (unit B b) = f b := by
  exact PointedMonoidAlgebra.lift_unit _ _
@[ext] theorem hom_ext {f g : Extension B →+* R}
    (h : ∀ b, f (unit B b) = g (unit B b)) : f = g := by
  apply Ideal.Quotient.ringHom_ext
  apply PointedMonoidAlgebra.hom_ext
  exact h

/-- Restriction along the universal coefficient map. -/
def restrict (f : Extension B →+* R) : Hom B R := (Hom.ofRingHom (R := Extension B) (S := R) f).comp (unit B)
/-- The universal property, with both inverse laws derived from the quotient. -/
def homEquiv : (Extension B →+* R) ≃ Hom B R where
  toFun := restrict
  invFun := lift
  left_inv f := by apply hom_ext; intro b; exact lift_unit _ _
  right_inv f := by ext b; exact lift_unit _ _
end Applications.Matroid.Coefficients.UniversalRing

namespace Applications.Matroid.Coefficients.UniversalRing
variable {B C D : Type*} [CommMonoidWithZero B] [CommMonoidWithZero C] [CommMonoidWithZero D]
  [NullRelation B] [NullRelation C] [NullRelation D]
variable {R S : Type*} [CommRing R] [CommRing S]

@[simp] theorem restrict_apply (f : Extension B →+* R) (b : B) : restrict f b = f (unit B b) := rfl

/-- A coefficient map induces a map between the actual universal quotients. -/
def map (f : Hom B C) : Extension B →+* Extension C := lift (R := Extension C) ((unit C).comp f)

@[simp] theorem map_unit (f : Hom B C) (b : B) : map f (unit B b) = unit C (f b) := lift_unit (R := Extension C) _ _

@[simp] theorem map_id : map (Hom.id B) = RingHom.id (Extension B) := by
  apply hom_ext (R := Extension B)
  intro b
  simp

@[simp] theorem map_comp (g : Hom C D) (f : Hom B C) :
    map (g.comp f) = (map g).comp (map f) := by
  apply hom_ext (R := Extension D)
  intro b
  simp

/-- The Hom equivalence is natural in the coefficient object. -/
theorem lift_comp (f : Hom B C) (g : Hom C R) : lift (g.comp f) = (lift g).comp (map f) := by
  apply hom_ext
  intro b
  simp

/-- The Hom equivalence is natural in the target ring. -/
theorem comp_lift (f : Hom B R) (g : R →+* S) :
    g.comp (lift f) = lift ((Hom.ofRingHom g).comp f) := by
  apply hom_ext
  intro b
  simp

/-- Evaluation of the universal ring of an ordinary ring. -/
def counit (R : Type*) [CommRing R] : Extension R →+* R := lift (Hom.id R)

@[simp] theorem counit_unit (r : R) : counit R (unit R r) = r := lift_unit _ _

/-- The coefficient unit becomes additive by its null-pair and null-triple laws. -/
def ringEquiv (R : Type*) [CommRing R] : Extension R ≃+* R where
  __ := counit R
  invFun := Hom.toRingHom (R := R) (S := Extension R) (unit R)
  left_inv x := by
    have h : (Hom.toRingHom (R := R) (S := Extension R) (unit R)).comp (counit R) = RingHom.id (Extension R) := by
      apply hom_ext (R := Extension R)
      intro r
      simp
    exact RingHom.congr_fun h x
  right_inv r := counit_unit r

@[simp] theorem ringEquiv_unit (r : R) : ringEquiv R (unit R r) = r := counit_unit r

@[simp] theorem ringEquiv_symm_apply (r : R) : (ringEquiv R).symm r = unit R r := rfl

/-- Ordinary ring recovery commutes with every ring map. -/
theorem ringEquiv_natural (f : R →+* S) :
    (ringEquiv S).toRingHom.comp (map (Hom.ofRingHom f)) =
      f.comp (ringEquiv R).toRingHom := by
  apply hom_ext
  intro r
  simp
end Applications.Matroid.Coefficients.UniversalRing

namespace Applications.Matroid.Coefficients.UniversalRing
variable {B C : Type*} [CommMonoidWithZero B] [CommMonoidWithZero C]
  [NullRelation B] [NullRelation C]

/-- The unit is natural even when extension loses coefficient information. -/
theorem unit_natural (f : Hom B C) :
    (Hom.ofRingHom (R := Extension B) (S := Extension C) (map f)).comp (unit B) =
      (unit C).comp f := by
  ext b
  exact map_unit f b

/-- The universal lift of the unit is the identity of the extension. -/
@[simp] theorem lift_unit_self : lift (R := Extension B) (unit B) = RingHom.id (Extension B) := by
  apply hom_ext (R := Extension B)
  intro b
  exact lift_unit _ b
end Applications.Matroid.Coefficients.UniversalRing
