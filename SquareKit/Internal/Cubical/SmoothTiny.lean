import SquareKit.Internal.Cubical.TinyBounds
import SquareKit.Internal.Cubical.SmoothSectionLine

/-! The mixed cylinder and the two interval adjunctions, stage by stage. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Interval
open CategoryTheory IndexedTree Box PathStart Presheaf SmoothPresentationSite
universe u v

abbrev lift := Functor.whiskeringRight Siteᵒᵖ Context.{u} Context.{u}
abbrev times := lift.obj Tiny.times.{u}
abbrev shift := lift.obj Tiny.shift.{u}
abbrev right := lift.obj (Cube.extension.op.ran (H := Type u))

def cylinders : Ordinary.{u} ⥤ Ordinary.{u} where
  obj P := cylinder P
  map f := cylinderMap f
  map_id _ := rfl
  map_comp _ _ := rfl

def compare (P : Ordinary.{u}) : times.obj P ≅ cylinder P where
  hom := transformation (P := times.obj P) (W := cylinder P)
    (fun x => ⟨x.1, rfl, x.2.down⟩) (by
      intro X Y I J x f k
      erw [Side.move_eq]
      rfl)
  inv := transformation (P := cylinder P) (W := times.obj P)
    (fun x => ⟨x.x, ULift.up x.r⟩) (by
      intro X Y I J x f k
      erw [Side.move_eq]
      rfl)
  hom_inv_id := rfl
  inv_hom_id := rfl

def comparison : times.{u} ≅ cylinders := NatIso.ofComponents compare (fun _ => rfl)

def exponential : cylinders.{u} ⊣ shift :=
  (Tiny.exponential.whiskerRight Siteᵒᵖ).ofNatIsoLeft comparison

def tiny : shift.{u} ⊣ right := Tiny.tiny.whiskerRight Siteᵒᵖ

variable {A W : Ordinary.{u}} {p : A ⟶ W}
theorem shift_bound (h : SmallFibers.{u, v} p) : SmallFibers.{u, v} (shift.map p) :=
  fun {X I} y => Tiny.shift_bound (p := p.app X) (fun _ z => h z) I y
theorem right_bound (h : SmallFibers.{u, v} p) : SmallFibers.{u, v} (right.map p) :=
  fun {X I} y => Tiny.tiny_bound (p := p.app X) (fun _ z => h z) I y
end SquareKit.Cubical.SmoothModes.Interval
