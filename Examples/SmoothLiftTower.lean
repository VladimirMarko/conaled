import SquareKit.Internal.Cubical.SmoothLiftCode
import SquareKit.Internal.Cubical.SmoothLiftTower

/-! A single level-zero decoder in two larger ambient contexts, and
two presentations of the same twice-raised family at level two. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothLiftTower
open CategoryTheory SquareKit.Cubical SmoothModes IndexedTree Mixed Mixed.Decoding
universe u v w

def successive : LocalCode ((decoderOps.{u}).up.{u+1, v+1}).up.{max (u+1) (v+1), w+1}
    decoderOps.{max u v w} :=
  (localLift.{u, v}.up.{max (u+1) (v+1), w+1}).trans localLift.{max u v, w}

def direct : LocalCode ((decoderOps.{u}).up.{u+1, v+1}).up.{max (u+1) (v+1), w+1}
    decoderOps.{max u v w} :=
  (decoderOps.{u}.flattenCode.{u+1, v+1, w+1}).trans localLift.{u, max v w}

theorem same_composition :
    Composition.pull local_lawful successive.{u, v, w}.square =
      Composition.pull local_lawful direct.{u, v, w}.square :=
  successive.recover.trans direct.recover.symm

theorem same_patch :
    localPatch.pull successive.{u, v, w}.square = localPatch.pull direct.{u, v, w}.square :=
  successive.patches.trans direct.patches.symm

example : SmallFibers.{2, 0} (raise.{1, 2}.map localMap.{0}) :=
  SmallFibers.up (universal_small (forgetPatch ≫ underlying))

example : localPatch.pull successive.{0, 1, 2}.square = localPatch.pull direct.{0, 1, 2}.square :=
  same_patch.{0, 1, 2}
end Examples.SmoothLiftTower
