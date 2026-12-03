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
