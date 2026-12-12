import SquareKit.Internal.Cubical.SmoothTreeRaise
import SquareKit.Internal.Cubical.SmoothPullbackPatch

/-! Lift the entries of an entire descent datum and its patch operations. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.IndexedTree
open CategoryTheory Limits Opposite SmoothPresentationSite
universe u v
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}
variable {A W B V : Ordinary.{u}} {π : A ⟶ W}

theorem raise_square {α : A ⟶ B} {τ : B ⟶ V} {σ : W ⟶ V} (e : IsPullback α π τ σ) :
    IsPullback (raise.{u,v}.map α) (raise.map π) (raise.map τ) (raise.map σ) := by
  have : PreservesLimit (cospan τ σ) raise.{u,v} := by unfold raise; infer_instance
  exact e.map raise.{u,v}

namespace Patching
variable {S : Sieve X.unop}
def upData (d : Descent A S I) : Descent (raise.{u,v}.obj A) S I where
  get {_} k {_ _} f h c hc := ULift.up (d.get k f h c hc)
  natural {_ _} k l {_ _} f h c hc := congrArg ULift.up (d.natural k l f h c hc)
  omit_zero {_} k {_ _ _ _} f h {_ _} hc hd {_ _} e := congrArg ULift.up (d.omit_zero k f h hc hd e)

def lowerData (d : Descent (raise.{u,v}.obj A) S I) : Descent A S I where
  get {_} k {_ _} f h c hc := (d.get k f h c hc).down
  natural {_ _} k l {_ _} f h c hc := congrArg ULift.down (d.natural k l f h c hc)
  omit_zero {_} k {_ _ _ _} f h {_ _} hc hd {_ _} e := congrArg ULift.down (d.omit_zero k f h hc hd e)

def up (R : Patching (Projection.ofMap π)) : Patching (Projection.ofMap (raise.{u,v}.map π)) where
  patch hs w d h := ⟨R.patch hs w.down (lowerData d)
    (fun {_} k {_ _} f hf c hc => congrArg ULift.down (h k f hf c hc))⟩
  patch_over _ _ _ _ := congrArg ULift.up (R.patch_over _ _ _ _)
  patch_move _ _ _ _ f k := congrArg ULift.up (R.patch_move _ _ _ _ f k)
  inverse S hs a r := ⟨R.inverse S hs a.down r⟩
  inverse_over S hs a r := congrArg ULift.up (R.inverse_over S hs a.down r)
  zero S hs a := congrArg ULift.up (R.zero S hs a.down)
  one S hs a := congrArg ULift.up (R.one S hs a.down)
  inverse_move S hs a r f k := congrArg ULift.up (R.inverse_move S hs a.down r f k)
def lower (R : Patching (Projection.ofMap (raise.{u,v}.map π))) : Patching (Projection.ofMap π) where
  patch hs w d h := (R.patch hs (ULift.up w) (upData d)
    (fun {_} k {_ _} f hf c hc => congrArg ULift.up (h k f hf c hc))).down
  patch_over _ _ _ _ := congrArg ULift.down (R.patch_over _ _ _ _)
  patch_move _ _ _ _ f k := congrArg ULift.down (R.patch_move _ _ _ _ f k)
  inverse S hs a r := (R.inverse S hs (ULift.up a) r).down
  inverse_over S hs a r := congrArg ULift.down (R.inverse_over S hs (ULift.up a) r)
  zero S hs a := congrArg ULift.down (R.zero S hs (ULift.up a))
  one S hs a := congrArg ULift.down (R.one S hs (ULift.up a))
  inverse_move S hs a r f k := congrArg ULift.down (R.inverse_move S hs (ULift.up a) r f k)

theorem up_lower (R : Patching (Projection.ofMap π)) : (R.up.{u,v}).lower = R := rfl

theorem lower_up (R : Patching (Projection.ofMap (raise.{u,v}.map π))) : R.lower.up = R := rfl

end Patching
end SquareKit.Cubical.SmoothModes.IndexedTree
