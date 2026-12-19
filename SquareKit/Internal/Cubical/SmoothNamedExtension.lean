import SquareKit.Internal.Cubical.SmoothCodeRestriction
import SquareKit.Internal.Cubical.SmoothLiftCode
import SquareKit.Internal.Cubical.SmoothCrispTriple

/-! Extend the given universe element and use its given map on terms.
Decoding a motive before extension supplies both coordinates canonically. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Extension
open CategoryTheory Limits IndexedTree Decoding PatchCode
universe u
variable {Y X W : Ordinary.{u+1}} {q : Y ⟶ X} {i : X ⟶ W}
    {Q : LocalOperations q} (C : LocalCode Q decoderOps.{u})
    (d : Extension i q)

def operations : LocalOperations d.display := decoderOps.pull d.decoded

def name : LocalCode d.operations decoderOps :=
  ⟨⟨d.code, d.front, d.decoded, rfl⟩, rfl⟩

abbrev Returns : Prop := d.name.Restricts C i d.unit

theorem named (I : LocalLifting i) : ∃ d : Extension i q, Returns C d := by
  obtain ⟨_, _, _, b, _, _, k, _⟩ := C.extend localUniverse I (toUnit W) (by
    apply NatTrans.ext
    funext Z
    exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
  have t : IsPullback C.map q localMap (i ≫ b.code) := k.symm ▸ C.square
  let d : Extension i q := ⟨b.code, C.map, t⟩
  exact ⟨d, d.unit_square, k, d.decoded.lift_fst _ _ _⟩

end SquareKit.Cubical.SmoothModes.Mixed.Extension

namespace SquareKit.Cubical.SmoothModes.Mixed
open CategoryTheory Limits IndexedTree Decoding PatchCode
universe u
variable {W X : Ordinary.{u+1}} {i : X ⟶ W} (P : X ⟶ V.{u})

def decodeName : LocalCode (decoderOps.pull (IsPullback.of_hasPullback localMap P)) decoderOps :=
  ⟨⟨P, _, IsPullback.of_hasPullback localMap P, rfl⟩, rfl⟩

theorem extend_name (I : LocalLifting i) :
    ∃ b : Extension i (pullback.snd localMap P), b.Returns (decodeName P) :=
  Extension.named (decodeName P) I

end SquareKit.Cubical.SmoothModes.Mixed

namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Decoding PatchCode
universe u
variable {K : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {a : Bool → (δ (A.obj here) ⟶ B)}
    (c : Extension (box p) (source q a)) (P : raw.obj (paths q a) ⟶ V.{u})

theorem named_family :
    ∃ b : Extension (inner c) (pullback.snd localMap P), b.Returns (decodeName P) :=
  extend_name P (inner_lifting c)

end SquareKit.Cubical.SmoothModes.Flat
