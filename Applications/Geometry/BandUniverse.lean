import Applications.Geometry.BandOpenImmersion
import Applications.Geometry.BandScheme
import Mathlib.Algebra.GroupWithZero.ULift

/-! # Affine comparison in a common universe

Geometry uses a fixed carrier and space universe. Explicit coefficient lifts
put independently sized bands into a common universe; no arbitrary nonaffine
space resizing is asserted.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Applications.Matroid.Coefficients
universe u v w z x y
namespace BandUniverse

/-- A coefficient lift with its exact original null relation. -/
def Lift (B : Type u) : Type (max u v) := ULift.{v} B

instance {B : Type u} [CommMonoidWithZero B] : CommMonoidWithZero (Lift.{u,v} B) :=
  inferInstanceAs (CommMonoidWithZero (ULift.{v} B))

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]

instance : NullRelation (Lift.{u,v} B) := ⟨fun s => IsNull (s.map ULift.down)⟩

instance : Band (Lift.{u,v} B) where
  empty := by
    change IsNull (0 : Multiset B)
    exact null_empty
  zero_cons s := by
    change IsNull ((0 ::ₘ s).map ULift.down) ↔ IsNull (s.map ULift.down)
    erw [Multiset.map_cons]
    change IsNull (0 ::ₘ s.map ULift.down) ↔ IsNull (s.map ULift.down)
    exact null_zero_cons _
  add {s t} hs ht := by
    change IsNull ((s + t).map ULift.down)
    erw [Multiset.map_add]
    exact Band.add hs ht
  scale a {s} hs := by
    change IsNull ((s.map (a * ·)).map ULift.down)
    erw [Multiset.map_map]
    have h := Band.scale a.down hs
    change IsNull ((s.map ULift.down).map (a.down * ·)) at h
    rw [Multiset.map_map] at h
    exact h
  unique_partner a := by
    obtain ⟨b, hb, hu⟩ := Band.unique_partner a.down
    refine ⟨ULift.up b, ?_, ?_⟩
    · exact hb
    · intro c hc
      exact ULift.ext (hu c.down hc)

/-- Raising coefficients preserves all finite null relations. -/
def up : Hom B (Lift.{u,v} B) where
  toFun := ULift.up
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_null {s} hs := by
    change IsNull ((s.map ULift.up).map ULift.down)
    simpa only [Multiset.map_map, Function.comp_def, Multiset.map_id'] using hs

/-- Lowering is the inverse null-preserving coefficient map. -/
def down : Hom (Lift.{u,v} B) B where
  toFun := ULift.down
  map_zero' := rfl
  map_one' := rfl
  map_mul' _ _ := rfl
  map_null h := h

omit [Band B] in
@[simp] theorem down_up (b : B) : down (up.{u,v} (B := B) b) = b := rfl
omit [Band B] in
@[simp] theorem up_down (b : Lift.{u,v} B) : up (down b) = b := rfl

variable {C : Type v} [CommMonoidWithZero C] [NullRelation C] [Band C]

/-- Lift a heterogeneous coefficient map to chosen target universes. -/
def map (f : Hom B C) : Hom (Lift.{u,w} B) (Lift.{v,z} C) :=
  (up (B := C)).comp (f.comp down)

omit [Band B] [Band C] in
@[simp] theorem map_apply (f : Hom B C) (b : Lift.{u,w} B) :
    (map f : Hom (Lift.{u,w} B) (Lift.{v,z} C)) b = ULift.up (f b.down) := rfl

/-- Raising and lowering recover the original heterogeneous Hom exactly. -/
def homEquiv : Hom B C ≃ Hom (Lift.{u,w} B) (Lift.{v,z} C) where
  toFun := map
  invFun f := down.comp (f.comp up)
  left_inv _f := Hom.ext fun _ => rfl
  right_inv _f := Hom.ext fun _b => rfl

/-- Independent source and target universes are compared inside their common maximum. -/
def affineHomEquiv : Hom B C ≃
    (BandScheme.affine (Lift.{v,u} C) ⟶ BandScheme.affine (Lift.{u,v} B)) :=
  homEquiv.trans BandScheme.affineHomEquiv

@[simp] theorem recover_affine (f : Hom B C) (b : B) :
    down (BandScheme.globalHom (affineHomEquiv f) (up b)) = f b := by
  change down (BandScheme.globalHom (BandScheme.specMap (map f)) (up b)) = _
  rw [BandScheme.globalHom_specMap]
  rfl

omit [Band B] in
/-- Exact finite nullity is unchanged by the universe lift. -/
theorem null_up_iff (s : Multiset B) : IsNull (s.map (up.{u,w} (B := B))) ↔ IsNull s := by
  constructor
  · intro h
    have hn := (down (B := B)).map_null h
    change IsNull ((s.map up).map down) at hn
    simpa only [Multiset.map_map, Function.comp_def, down_up, Multiset.map_id'] using hn
  · exact up.map_null

omit [Band B] in
@[simp] theorem map_id : (map (Hom.id B) : Hom (Lift.{u,w} B) (Lift.{u,w} B)) = Hom.id _ :=
  Hom.ext fun _ => rfl

variable {D : Type w} [CommMonoidWithZero D] [NullRelation D] [Band D]

omit [Band B] [Band C] [Band D] in
@[simp] theorem map_comp (f : Hom B C) (g : Hom C D) :
    (map (g.comp f) : Hom (Lift.{u,x} B) (Lift.{w,z} D)) =
      (map g : Hom (Lift.{v,y} C) (Lift.{w,z} D)).comp (map f) :=
  Hom.ext fun _ => rfl

omit [Band B] [Band C] in
/-- Raising commutes with every coefficient change. -/
theorem up_natural (f : Hom B C) :
    (map f : Hom (Lift.{u,w} B) (Lift.{v,z} C)).comp up = up.comp f :=
  Hom.ext fun _ => rfl

omit [Band B] [Band C] in
/-- Lowering commutes with every coefficient change. -/
theorem down_natural (f : Hom B C) :
    down.comp (map f : Hom (Lift.{u,w} B) (Lift.{v,z} C)) = f.comp down :=
  Hom.ext fun _ => rfl

/-- In one common universe the lifted intrinsic geometric maps preserve composition. -/
theorem affine_comp (f : Hom B C) (g : Hom C D) :
    BandScheme.specMap (map (g.comp f) :
      Hom (Lift.{u,max v w} B) (Lift.{w,max u v} D)) =
    BandScheme.specMap (map g : Hom (Lift.{v,max u w} C) (Lift.{w,max u v} D)) ≫
      BandScheme.specMap (map f) := by
  have he : (map (g.comp f) : Hom (Lift.{u,max v w} B) (Lift.{w,max u v} D)) =
      (map g : Hom (Lift.{v,max u w} C) (Lift.{w,max u v} D)).comp (map f) := map_comp f g
  rw [he, BandScheme.specMap_comp]

@[simp] theorem affine_id :
    BandScheme.specMap (map (Hom.id B) : Hom (Lift.{u,w} B) (Lift.{u,w} B)) =
      𝟙 (BandScheme.affine (Lift.{u,w} B)) := by
  rw [map_id, BandScheme.specMap_id]

end BandUniverse

namespace BandUniverse
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B] (a : B)
abbrev Principal := BandLocalization.Carrier (Submonoid.powers a)
abbrev LiftedPrincipal := BandLocalization.Carrier (Submonoid.powers (up.{u,v} a))

def principalUp : Hom (Principal a) (LiftedPrincipal.{u,v} a) :=
  BandLocalization.lift (Submonoid.powers a)
    ((BandLocalization.unit (Submonoid.powers (up.{u,v} a))).comp up) (by
      intro s
      obtain ⟨n, hn⟩ := s.property
      change IsUnit ((BandLocalization.unit _).toMonoidWithZeroHom (up (s : B)))
      rw [← hn, map_pow, map_pow]
      exact ((Localization.monoidOf (Submonoid.powers (up.{u,v} a))).map_units
        ⟨up a, Submonoid.mem_powers _⟩).pow n)

def principalDown : Hom (LiftedPrincipal.{u,v} a) (Principal a) :=
  BandLocalization.lift (Submonoid.powers (up.{u,v} a))
    ((BandLocalization.unit (Submonoid.powers a)).comp down) (by
      intro s
      obtain ⟨n, hn⟩ := s.property
      change IsUnit ((BandLocalization.unit _).toMonoidWithZeroHom (down (s : Lift.{u,v} B)))
      rw [← hn, map_pow, map_pow]
      exact ((Localization.monoidOf (Submonoid.powers a)).map_units
        ⟨a, Submonoid.mem_powers _⟩).pow n)

theorem principalUp_unit (b : B) : principalUp.{u,v} a (BandLocalization.unit _ b) =
    BandLocalization.unit _ (up b) := BandLocalization.lift_of _ _ _ b

theorem principalDown_unit (b : Lift.{u,v} B) : principalDown a (BandLocalization.unit _ b) =
    BandLocalization.unit _ (down b) := BandLocalization.lift_of _ _ _ b

theorem principalDown_up : (principalDown.{u,v} a).comp (principalUp a) = Hom.id _ := by
  apply Hom.ext
  have h : ((principalDown.{u,v} a).comp (principalUp a)).toMonoidWithZeroHom =
      (Hom.id (Principal a)).toMonoidWithZeroHom := by
    apply PointedMonoidLocalization.hom_ext
    intro b
    change principalDown a (principalUp a (BandLocalization.unit _ b)) = BandLocalization.unit _ b
    rw [principalUp_unit, principalDown_unit, down_up]
  exact DFunLike.congr_fun h

theorem principalUp_down : (principalUp.{u,v} a).comp (principalDown a) = Hom.id _ := by
  apply Hom.ext
  have h : ((principalUp.{u,v} a).comp (principalDown a)).toMonoidWithZeroHom =
      (Hom.id (LiftedPrincipal.{u,v} a)).toMonoidWithZeroHom := by
    apply PointedMonoidLocalization.hom_ext
    intro b
    change principalUp a (principalDown a (BandLocalization.unit _ b)) = BandLocalization.unit _ b
    rw [principalDown_unit, principalUp_unit, up_down]
  exact DFunLike.congr_fun h

def principalLiftIso : BandCat.of (Lift.{u,v} (Principal a)) ≅ BandCat.of (LiftedPrincipal.{u,v} a) where
  hom := (principalUp a).comp down
  inv := up.comp (principalDown a)
  hom_inv_id := by
    apply Hom.ext
    intro b
    change up (principalDown a (principalUp a (down b))) = b
    have h := congrArg (fun f : Hom (Principal a) (Principal a) => f (down b)) (principalDown_up.{u,v} a)
    exact (congrArg up h).trans (up_down b)
  inv_hom_id := by
    apply Hom.ext
    intro b
    change principalUp a (down (up (principalDown a b))) = b
    exact congrArg (fun f : Hom (LiftedPrincipal.{u,v} a) (LiftedPrincipal.{u,v} a) => f b) (principalUp_down a)
theorem principalLiftIso_unit (b : Lift.{u,v} B) :
    (principalLiftIso a).inv (BandLocalization.unit _ b) =
      (map (BandLocalization.unit (Submonoid.powers a)) :
        Hom (Lift.{u,v} B) (Lift.{u,v} (Principal a))) b := by
  change up (principalDown a (BandLocalization.unit _ b)) = _
  rw [principalDown_unit]
  rfl

theorem liftedPrincipal_factor :
    (map (BandLocalization.unit (Submonoid.powers a)) :
      Hom (Lift.{u,v} B) (Lift.{u,v} (Principal a))) =
      (principalLiftIso a).inv.comp (BandLocalization.unit (Submonoid.powers (up a))) := by
  apply Hom.ext
  intro b
  exact (principalLiftIso_unit a b).symm

instance liftedPrincipal_open : BandSpace.IsOpenImmersion
    (BandScheme.specMap (map (BandLocalization.unit (Submonoid.powers a)) :
      Hom (Lift.{u,v} B) (Lift.{u,v} (Principal a)))) := by
  rw [liftedPrincipal_factor, BandScheme.specMap_comp]
  let e := BandScheme.spec.mapIso (principalLiftIso.{u,v} a).op
  have hi : BandSpace.IsOpenImmersion (BandScheme.specMap (principalLiftIso.{u,v} a).inv) := by
    change AlgebraicGeometry.SheafedSpace.IsOpenImmersion (BandSpace.toBand.map e.inv)
    infer_instance
  have hj := BandScheme.principal_isOpenImmersion (Lift.{u,v} B) (up a)
  exact BandSpace.comp_open _ _
theorem liftedPrincipal_range :
    Set.range (BandScheme.specMap (map (BandLocalization.unit (Submonoid.powers a)) :
      Hom (Lift.{u,v} B) (Lift.{u,v} (Principal a)))).hom.hom.base =
      PointedMonoidSpectrum.basicOpen (up.{u,v} a) := by
  rw [liftedPrincipal_factor, BandScheme.specMap_comp]
  let e := BandScheme.spec.mapIso (principalLiftIso.{u,v} a).op
  have hs : Function.Surjective e.inv.hom.hom.base := by
    intro y
    refine ⟨e.hom.hom.hom.base y, ?_⟩
    exact congrArg (fun f => f.hom.hom.base y) e.hom_inv_id
  change Set.range (fun x =>
    (PointedMonoidSheaf.affineMap (PointedMonoidLocalization.of
      (Submonoid.powers (up.{u,v} a)))).hom.base (e.inv.hom.hom.base x)) = _
  refine Eq.trans ?_ (PointedMonoidScheme.principal_range (up.{u,v} a))
  apply Set.ext
  intro q
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨e.inv.hom.hom.base x, hx⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hs y
    exact ⟨x, hy⟩
end BandUniverse

namespace BandUniverse
variable {A : Type v} {B : Type u} [CommMonoidWithZero A] [NullRelation A] [Band A]
  [CommMonoidWithZero B] [NullRelation B] [Band B]
def homFromLiftEquiv : Hom (Lift.{v,w} A) B ≃ Hom A B where
  toFun f := f.comp up
  invFun f := f.comp down
  left_inv _f := Hom.ext fun _ => rfl
  right_inv _f := Hom.ext fun _ => rfl
end BandUniverse
