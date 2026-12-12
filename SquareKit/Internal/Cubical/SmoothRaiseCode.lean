import SquareKit.Internal.Cubical.SmoothDisplayCode
import SquareKit.Internal.Cubical.SmoothRaiseChange

/-! Raising both sides of a classifying square preserves the selected operations. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u v w
variable {A W B V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ V}

theorem SmallFibers.up (h : SmallFibers.{u, v} p) :
    SmallFibers.{max u w, v} (raise.{u, w}.map p) := by
  intro X I z
  let f : {a : Value (raise.{u, w}.obj A) X I // atLabel (raise.map p) a = z} →
      {a : Value A X I // atLabel p a = z.down} :=
    fun a => ⟨a.val.down, congrArg ULift.down a.property⟩
  have := h (X := X) (I := I) z.down
  apply small_of_injective (f := f)
  intro a b t
  exact Subtype.ext (ULift.ext (congrArg Subtype.val t))

theorem SmallFibers.enlarge (h : SmallFibers.{u, v} p) : SmallFibers.{u, max v w} p := by
  intro X I z
  have := h (X := X) (I := I) z
  exact small_lift.{u, w, v} _

def LocalOperations.up (P : LocalOperations p) : LocalOperations (raise.{u, v}.map p) :=
  ⟨_, Composition.up_lawful P.lawful, P.patch.up⟩

def DisplayCode.up {F : Composition p} {G : Composition q} {hG : G.Lawful}
    (c : DisplayCode F hG) :
    DisplayCode (Composition.up.{u, v} c.lawful) (Composition.up_lawful hG) where
  code := raise.map c.code
  map := raise.map c.map
  square := raise_square c.square
  recover := by
    rw [← Composition.up_pull c.square hG]
    cases c
    subst F
    rfl

def LocalCode.up {P : LocalOperations p} {Q : LocalOperations q} (c : LocalCode P Q) :
    LocalCode P.up.{u, v} Q.up where
  toDisplayCode := c.toDisplayCode.up
  patches := (Patching.up_pull c.square Q.patch).symm.trans (congrArg Patching.up c.patches)
end SquareKit.Cubical.SmoothModes
