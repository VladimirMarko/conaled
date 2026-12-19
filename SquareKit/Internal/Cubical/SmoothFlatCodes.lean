import SquareKit.Internal.Cubical.SmoothCrispTypes
import SquareKit.Internal.Cubical.SmoothFlatSource

/-! Use the cartesian square classifying Flat to read terms.
The inverse on a fiber has strict computation on boxes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Mixed Decoding Flat
universe u

structure FlatCodes where
  codes : Context.{u}
  total : Ordinary.{u}
  family : total ⟶ δ codes
  operations : LocalOperations family
  nextType : codes ⟶ codes
  nextMap : Flat.space family ⟶ total
  square : IsPullback nextMap (Flat.display family) family (delta nextType)

def flatCodes : FlatCodes.{u+1} :=
  ⟨_, _, _, Types.operations, _, _, Types.classified Types.flatName⟩

namespace FlatCodes
variable {K L : Context.{u}} (U : FlatCodes.{u})
variable {X Y : Ordinary.{u}} {b : X ⟶ δ U.codes}

abbrev Value (b : X ⟶ δ U.codes) := {x : X ⟶ U.total // x ≫ U.family = b}
abbrev step (U : FlatCodes.{u}) := delta U.nextType
namespace Value
variable {U}

def pre (x : Value U b) (g : Y ⟶ X) : Value U (g ≫ b) :=
  ⟨g ≫ x.val, (Category.assoc _ _ _).trans (congrArg (g ≫ ·) x.property)⟩

def read (x : Value U (b ≫ U.step)) : X ⟶ Flat.space U.family :=
  U.square.lift x.val b x.property

theorem read_map (x : Value U (b ≫ U.step)) : x.read ≫ U.nextMap = x.val :=
  U.square.lift_fst _ _ _

theorem read_over (x : Value U (b ≫ U.step)) : x.read ≫ display U.family = b :=
  U.square.lift_snd _ _ _

def counit (x : Value U (b ≫ U.step)) : Value U b :=
  ⟨x.read ≫ exit U.operations, by erw [Category.assoc, exit_over, x.read_over]⟩

def box {v : K ⟶ U.codes} (x : Value U (delta v)) : Value U (delta (v ≫ U.nextType)) :=
  ⟨introMap U.family x.val ≫ U.nextMap, by
    have e : U.nextMap ≫ U.family = display U.family ≫ U.step := U.square.w
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ U.step) (Source.box_over v x.property))))⟩

theorem read_box {v : K ⟶ U.codes} (x : Value U (delta v)) :
    read (b := delta v) x.box = introMap U.family x.val := by
  apply U.square.hom_ext
  · exact U.square.lift_fst _ _ _
  · exact (read_over (b := delta v) x.box).trans (Source.box_over v x.property).symm

theorem counit_box {v : K ⟶ U.codes} (x : Value U (delta v)) :
    counit (b := delta v) x.box = x := by
  apply Subtype.ext
  change read (b := delta v) x.box ≫ exit U.operations = _
  erw [read_box, introMap, Category.assoc, exit_box, raw_eval]

theorem box_pre {v : K ⟶ U.codes} (x : Value U (delta v)) (l : L ⟶ K) :
    (box (v := l ≫ v) (x.pre (delta l))).val = delta l ≫ x.box.val := by
  change (raw.map (delta l ≫ x.val) ≫ Flat.box _) ≫ _ = _
  erw [raw.map_comp, Category.assoc, Category.assoc]

end Value
end SquareKit.Cubical.SmoothModes.Crisp.FlatCodes
