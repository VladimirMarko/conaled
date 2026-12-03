import Applications.Matroid.BandPresentation
import Applications.Matroid.CoefficientRing
import Applications.Geometry.PointedMonoidLocalization

/-! # Localization of bands

Null sums admit a common denominator with null numerators. Equality in the
multiplicative localization permits an extra denominator multiplier, including
for noncancellative monoids and localization at zero.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.BandLocalization
open Band
universe u v
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
variable (S : Submonoid B)

/-- A wrapper keeps localized band nullity separate from ring nullity on the same fractions. -/
def Carrier := Localization S
instance : CommMonoidWithZero (Carrier S) := inferInstanceAs (CommMonoidWithZero (Localization S))

abbrev of : B →*₀ Carrier S := PointedMonoidLocalization.of S

/-- Finite numerator witnesses after multiplication by a common denominator. -/
def Numerators (d : S) (s : Multiset (Carrier S)) (t : Multiset B) : Prop :=
  Multiset.Rel (fun x a => x * of S d = of S a) s t

/-- Localized nullity retains a common denominator and actual source null sums. -/
instance : NullRelation (Carrier S) :=
  ⟨fun s => ∃ d : S, ∃ t : Multiset B, IsNull t ∧ Numerators S d s t⟩

omit [NullRelation B] [Band B] in
theorem numerators_mul {d : S} {s : Multiset (Carrier S)} {t : Multiset B}
    (h : Numerators S d s t) (e : S) : Numerators S (d*e) s (t.map (e.val * ·)) := by
  apply Multiset.rel_map_right.mpr
  exact h.mono fun x _ a _ hx => by
    change x * of S (d.val*e.val) = of S (e.val*a)
    rw [map_mul, ← mul_assoc, hx, map_mul, mul_comm (of S a)]

omit [Band B] in
theorem null_of {s : Multiset B} (h : IsNull s) : IsNull (s.map (of S)) := by
  refine ⟨1,s,h,?_⟩
  apply Multiset.rel_map_left.mpr
  exact Multiset.rel_refl_of_refl_on fun a _ => by simp

theorem null_zero_cons (s : Multiset (Carrier S)) : IsNull (0 ::ₘ s) ↔ IsNull s := by
  constructor
  · rintro ⟨d,t,ht,hr⟩
    obtain ⟨a,t',ha,hrTail,rfl⟩ := Multiset.rel_cons_left.mp hr
    have haz : of S a = 0 := by simpa only [zero_mul] using ha.symm
    obtain ⟨e,he⟩ := (Localization.monoidOf S).map_eq_zero_iff.mp haz
    refine ⟨d*e,t'.map (e.val * ·),?_,numerators_mul S hrTail e⟩
    have hs := Band.scale e.val ht
    simpa only [Multiset.map_cons, he, Coefficients.null_zero_cons] using hs
  · rintro ⟨d,t,ht,hr⟩
    exact ⟨d,0 ::ₘ t,(Coefficients.null_zero_cons _).mpr ht,
      Multiset.Rel.cons (by simp) hr⟩

theorem null_add {s t : Multiset (Carrier S)} (hs : IsNull s) (ht : IsNull t) :
    IsNull (s+t) := by
  obtain ⟨d,a,ha,hs⟩ := hs
  obtain ⟨e,b,hb,ht⟩ := ht
  refine ⟨d*e,a.map (e.val * ·) + b.map (d.val * ·),
    Band.add (Band.scale _ ha) (Band.scale _ hb), ?_⟩
  exact (numerators_mul S hs e).add (by
    change Numerators S (d*e) t (b.map (d.val * ·))
    simpa only [mul_comm e d] using numerators_mul S ht d)

theorem null_scale (c : Carrier S) {s : Multiset (Carrier S)} (hs : IsNull s) :
    IsNull (s.map (c * ·)) := by
  obtain ⟨d,t,ht,hs⟩ := hs
  obtain ⟨⟨a,e⟩,hc⟩ := (Localization.monoidOf S).surj c
  change c * of S e = of S a at hc
  refine ⟨d*e,t.map (a * ·),Band.scale a ht,?_⟩
  apply Multiset.rel_map.mpr
  exact hs.mono fun x _ b _ hx => by
    change (c*x)*of S (d.val*e.val) = of S (a*b)
    calc
      (c*x)*of S (d.val*e.val) = (c*of S e)*(x*of S d) := by rw [map_mul]; ac_rfl
      _ = of S a * of S b := by rw [hc,hx]
      _ = of S (a*b) := (map_mul _ _ _).symm

theorem negative_numerator {x : Carrier S} {a : B} {d : S}
    (h : x * of S d = of S a) :
    (of S (negative 1) * x) * of S d = of S (negative a) := by
  rw [mul_assoc, h, negative_eq_mul a, map_mul, mul_comm]

theorem null_pair (x : Carrier S) :
    IsNull (x ::ₘ of S (negative 1)*x ::ₘ 0) := by
  obtain ⟨⟨a,d⟩,hx⟩ := (Localization.monoidOf S).surj x
  exact ⟨d,a ::ₘ negative a ::ₘ 0,Band.null_pair a,
    Multiset.Rel.cons hx (Multiset.Rel.cons (negative_numerator S hx) Multiset.Rel.zero)⟩

theorem partner_unique {x y : Carrier S} (h : IsNull (x ::ₘ y ::ₘ 0)) :
    y = of S (negative 1)*x := by
  obtain ⟨d,t,ht,hr⟩ := h
  obtain ⟨a,t',ha,hrTail,rfl⟩ := Multiset.rel_cons_left.mp hr
  obtain ⟨b,t'',hb,hrEmpty,rfl⟩ := Multiset.rel_cons_left.mp hrTail
  have hz : t'' = 0 := Multiset.rel_zero_left.mp hrEmpty
  subst t''
  have hneg : b = negative a := Band.eq_negative ht
  apply ((Localization.monoidOf S).map_units d).mul_left_inj.mp
  exact hb.trans (hneg ▸ (negative_numerator S ha).symm)

instance : Band (Carrier S) where
  empty := ⟨1,0,Coefficients.null_empty,Multiset.Rel.zero⟩
  zero_cons := null_zero_cons S
  add := null_add S
  scale := null_scale S
  unique_partner x := ⟨of S (negative 1)*x,null_pair S x,fun _ h => partner_unique S h⟩

/-- The existing multiplicative localization map, now with null preservation. -/
def unit : Hom B (Carrier S) where
  __ := of S
  map_null h := null_of S h

variable {C : Type v} [CommMonoidWithZero C] [NullRelation C] [Band C]

omit [Band B] in
/-- A multiplicative localization lift preserves nullity once it does so on B. -/
theorem lift_preserves_null (g : Carrier S →*₀ C) (f : Hom B C)
    (hgf : ∀ a, g (of S a) = f a) {s : Multiset (Carrier S)} (hs : IsNull s) :
    IsNull (s.map g) := by
  obtain ⟨d,t,ht,hr⟩ := hs
  obtain ⟨u,hu⟩ := ((Localization.monoidOf S).map_units d).map g
  have he : s.map (fun x => g x * (u : C)) = t.map f := by
    apply Multiset.rel_eq.mp
    apply Multiset.rel_map.mpr
    exact hr.mono fun x _ a _ hx => by
      have hu' : (u : C) = g (of S d) := hu
      rw [hu', ← map_mul, hx, hgf]
  have hh : IsNull (s.map (fun x => g x * (u : C))) := he.symm ▸ f.map_null ht
  have hi := Band.scale (↑u⁻¹ : C) hh
  rw [Multiset.map_map] at hi
  have hfun : (fun x => (↑u⁻¹ : C) * (g x * (u : C))) = g := by
    funext x
    calc
      (↑u⁻¹ : C) * (g x * (u : C)) = g x * ((↑u⁻¹ : C) * (u : C)) := by ac_rfl
      _ = g x := by simp
  exact hfun ▸ hi

/-- The null-preserving universal localization lift. -/
def lift (f : Hom B C) (h : ∀ s : S, IsUnit (f s)) : Hom (Carrier S) C where
  __ := PointedMonoidLocalization.lift S f.toMonoidWithZeroHom h
  map_null hs := lift_preserves_null S _ f
    (PointedMonoidLocalization.lift_of S f.toMonoidWithZeroHom h) hs

omit [Band B] in
@[simp] theorem lift_of (f : Hom B C) (h) (a : B) :
    lift S f h (of S a) = f a := PointedMonoidLocalization.lift_of S _ h a

/-- Maps from the localized band are exactly coefficient maps inverting S. -/
def homEquiv : Hom (Carrier S) C ≃ {f : Hom B C // ∀ s : S, IsUnit (f s)} where
  toFun f := ⟨f.comp (unit S), fun s => ((Localization.monoidOf S).map_units s).map f.toMonoidWithZeroHom⟩
  invFun f := lift S f.val f.property
  left_inv f := by
    apply Hom.ext
    have he : (lift S (f.comp (unit S))
        (fun s => ((Localization.monoidOf S).map_units s).map f.toMonoidWithZeroHom)).toMonoidWithZeroHom =
        f.toMonoidWithZeroHom := by
      apply PointedMonoidLocalization.hom_ext
      intro a
      exact lift_of S _ _ a
    exact DFunLike.congr_fun he
  right_inv f := by apply Subtype.ext; ext a; exact lift_of S f.val f.property a

omit [NullRelation B] [Band B] in
/-- Localization at a denominator zero retains the one-element band. -/
theorem subsingleton_iff : Subsingleton (Carrier S) ↔ 0 ∈ S :=
  PointedMonoidLocalization.subsingleton_iff S

local instance extensionCommRing : CommRing (UniversalRing.Extension B) := inferInstance

/-- Images of band denominators after imposing the coefficient null equations. -/
def ringDenominators : Submonoid (UniversalRing.Extension B) :=
  S.map (UniversalRing.unit B).toMonoidWithZeroHom.toMonoidHom

abbrev RingLocalization := Localization (ringDenominators S)

instance ringLocalizationCommRing : CommRing (RingLocalization S) := inferInstance

def toRingLocalization : Hom B (RingLocalization S) :=
  (Hom.ofRingHom (algebraMap (UniversalRing.Extension B) (RingLocalization S))).comp
    (UniversalRing.unit B)

omit [Band B] in
theorem toRingLocalization_isUnit (s : S) : IsUnit (toRingLocalization S s) :=
  IsLocalization.map_units (M := ringDenominators S) (RingLocalization S)
    ⟨UniversalRing.unit B s, ⟨s,s.property,rfl⟩⟩

/-- Extend actual localized null-preserving coefficients by ring linearity. -/
def extensionToLocalization : UniversalRing.Extension (Carrier S) →+* RingLocalization S :=
  UniversalRing.lift (lift S (toRingLocalization S) (toRingLocalization_isUnit S))

/-- The inverse ring map uses the existing ring localization property. -/
def localizationToExtension : RingLocalization S →+* UniversalRing.Extension (Carrier S) :=
  IsLocalization.lift (M := ringDenominators S) (S := RingLocalization S)
    (g := UniversalRing.map (unit S)) (by
      intro s
      obtain ⟨a,ha,he⟩ := s.property
      have heq : (s : UniversalRing.Extension B) = UniversalRing.unit B a := he.symm
      rw [heq, UniversalRing.map_unit]
      change IsUnit (UniversalRing.unit (Carrier S) (of S a))
      exact ((Localization.monoidOf S).map_units ⟨a,ha⟩).map
        (UniversalRing.unit (Carrier S)).toMonoidWithZeroHom)

omit [Band B] in
@[simp] theorem extensionToLocalization_unit_of (a : B) :
    extensionToLocalization S (UniversalRing.unit (Carrier S) (of S a)) =
      algebraMap (UniversalRing.Extension B) (RingLocalization S) (UniversalRing.unit B a) := by
  rw [extensionToLocalization, UniversalRing.lift_unit, lift_of]
  rfl

omit [Band B] in
@[simp] theorem localizationToExtension_algebraMap (a : UniversalRing.Extension B) :
    localizationToExtension S (algebraMap (UniversalRing.Extension B) (RingLocalization S) a) =
      UniversalRing.map (unit S) a := IsLocalization.lift_eq _ _

/-- Universal ring extension commutes with band localization, including null equations. -/
def ringEquiv : UniversalRing.Extension (Carrier S) ≃+* RingLocalization S := by
  refine RingEquiv.ofRingHom (extensionToLocalization S) (localizationToExtension S) ?_ ?_
  · apply IsLocalization.ringHom_ext (ringDenominators S)
      (S := RingLocalization S) (P := RingLocalization S)
    apply UniversalRing.hom_ext
    intro a
    simp only [RingHom.comp_apply, localizationToExtension_algebraMap, UniversalRing.map_unit, RingHom.id_apply]
    exact extensionToLocalization_unit_of S a
  · apply UniversalRing.hom_ext
    have he : ((localizationToExtension S).toMonoidWithZeroHom.comp
        (lift S (toRingLocalization S) (toRingLocalization_isUnit S)).toMonoidWithZeroHom) =
        (UniversalRing.unit (Carrier S)).toMonoidWithZeroHom := by
      apply PointedMonoidLocalization.hom_ext
      intro a
      simp only [MonoidWithZeroHom.comp_apply]
      change localizationToExtension S (lift S (toRingLocalization S) _ (of S a)) =
        UniversalRing.unit (Carrier S) (of S a)
      rw [lift_of]
      change localizationToExtension S
        (algebraMap (UniversalRing.Extension B) (RingLocalization S) (UniversalRing.unit B a)) =
        UniversalRing.unit (Carrier S) (of S a)
      rw [localizationToExtension_algebraMap, UniversalRing.map_unit]
      rfl
    intro a
    change localizationToExtension S (extensionToLocalization S
      (UniversalRing.unit (Carrier S) a)) = UniversalRing.unit (Carrier S) a
    rw [extensionToLocalization, UniversalRing.lift_unit]
    exact DFunLike.congr_fun he a

end Applications.Matroid.Coefficients.BandLocalization
