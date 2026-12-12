import SquareKit.Internal.Cubical.SmoothTransportFiber

/-! Relative extension of homotopy fibers over a specified base. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {W T A P Q : Ordinary.{u}} {a : A ⟶ W} {e : T ⟶ A}
    {φ : Extent P} {θ : Extent W}

/-- Partial fiber data with a path in the ambient display. -/
structure PartialFiber (a : A ⟶ W) (e : T ⟶ A) (φ : Extent P) where
  b : P ⟶ A
  y : φ.part ⟶ T
  path : Line φ.part A
  above : path.Above a (Line.const (φ.incl ≫ b ≫ a))
  start : path.atEnd false = y ≫ e
  finish : path.atEnd true = φ.incl ≫ b

def PartialFiber.pre (d : PartialFiber a e φ) (σ : Q ⟶ P) :
    PartialFiber a e (φ.reindex σ) where
  b := σ ≫ d.b
  y := φ.along σ ≫ d.y
  path := d.path.reindex (φ.along σ)
  above x := d.above (atLabel (φ.along σ) x)
  start := (congrArg (φ.along σ ≫ ·) d.start).trans (Category.assoc _ _ _).symm
  finish := congrArg (φ.along σ ≫ ·) d.finish

theorem PartialFiber.over (d : PartialFiber a e φ) :
    d.y ≫ e ≫ a = φ.incl ≫ d.b ≫ a := by
  rw [← Category.assoc, ← d.start]
  exact Line.Above.atEnd d.above false

structure FiberExtension (a : A ⟶ W) (e : T ⟶ A) (θ : Extent W) where
  lift : ∀ {P : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ),
    (θ.reindex (d.b ≫ a)).Full → (P ⟶ T)
  path : ∀ {P : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ),
    (θ.reindex (d.b ≫ a)).Full → Line P A

structure FiberExtension.Lawful (F : FiberExtension a e θ) : Prop where
  above : ∀ {P : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ) (h),
    (F.path d h).Above a (Line.const (d.b ≫ a))
  start : ∀ {P : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ) (h),
    (F.path d h).atEnd false = F.lift d h ≫ e
  finish : ∀ {P : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ) (h),
    (F.path d h).atEnd true = d.b
  lift_face : ∀ {P : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ) (h),
    φ.incl ≫ F.lift d h = d.y
  path_face : ∀ {P : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ) (h),
    (F.path d h).reindex φ.incl = d.path
  lift_pre : ∀ {P Q : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ) (h) (σ : Q ⟶ P),
    σ ≫ F.lift d h = F.lift (d.pre σ) (fun x => h (atLabel σ x))
  path_pre : ∀ {P Q : Ordinary.{u}} {φ : Extent P} (d : PartialFiber a e φ) (h) (σ : Q ⟶ P),
    (F.path d h).reindex σ = F.path (d.pre σ) (fun x => h (atLabel σ x))
end SquareKit.Cubical.SmoothModes
