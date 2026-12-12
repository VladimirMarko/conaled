import SquareKit.Internal.Cubical.SmoothRaiseCode
import SquareKit.Internal.Cubical.SmoothLocalPatch

/-! Universe inclusion by classifying the entire raised decoder.
Substitution and inclusion compose on the presented display. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Mixed Mixed.Decoding
universe u v
variable {A B C U V W : Ordinary.{u}} {p : A ⟶ U} {q : B ⟶ V} {r : C ⟶ W}

def DisplayCode.trans {F : Composition p} {G : Composition q} {H : Composition r}
    {hG : G.Lawful} {hH : H.Lawful} (c : DisplayCode F hG) (d : DisplayCode G hH) :
    DisplayCode F hH where
  code := c.code ≫ d.code
  map := c.map ≫ d.map
  square := c.square.paste_horiz d.square
  recover := (d.pre c.square).recover.trans c.recover

def LocalCode.trans {P : LocalOperations p} {Q : LocalOperations q} {R : LocalOperations r}
    (c : LocalCode P Q) (d : LocalCode Q R) : LocalCode P R where
  toDisplayCode := c.toDisplayCode.trans d.toDisplayCode
  patches := (d.pre c.square).patches.trans c.patches

namespace Mixed.Decoding

def filledLift := classifyFilled.{max u v}
  (SmallFibers.enlarge.{max (u+1) (v+1), u, v}
    (SmallFibers.up.{u+1, u, v+1} (universal_small underlying)))
  (Composition.up_lawful composition_lawful)

def localLift := classifyLocal.{max u v}
  (SmallFibers.enlarge.{max (u+1) (v+1), u, v}
    (SmallFibers.up.{u+1, u, v+1} (universal_small (forgetPatch ≫ underlying))))
  decoderOps.up

def filledSuccessor := classifyFilled.{u+1}
  (SmallFibers.up.{u+1, u+1, u+2} (p := toUnit baseCodes) (fun {_ _} _ => small_self _))
  (Composition.up_lawful universeComposition_lawful.{u})

def localUniverse : LocalOperations (toUnit PatchCode.V.{u}) :=
  ⟨_, PatchCode.localComposition_lawful, PatchCode.patching⟩

def localSuccessor := classifyLocal.{u+1}
  (SmallFibers.up.{u+1, u+1, u+2} (p := toUnit PatchCode.V) (fun {_ _} _ => small_self _))
  (localUniverse.{u}).up
end Mixed.Decoding
end SquareKit.Cubical.SmoothModes
