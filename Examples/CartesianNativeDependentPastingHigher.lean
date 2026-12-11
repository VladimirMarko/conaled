import SquareKit.Internal.Cubical.CartesianNativePastingFaithfulness
import Examples.CartesianHigherSeparation

/-! A nontrivial second-path observation survives the actual four-cell paste.
The control uses the native output and the proved reflection map. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.CartesianNativeDependentPastingHigher
open CategoryTheory SquareKit.Cubical.Cartesian Examples.CartesianHigherSeparation
noncomputable section
abbrev Γ := raisedContext Examples.CartesianHigherSeparation.point
abbrev A := SmallUniverse.family Γ
def p := Term.map (SmallUniverse.NativeUnivalence.equivToPath (classified 1).code (classified 1).code)
  (EquivalenceFamilies.identitySection decodedGroup
    (SmallUniverse.NativeDecode.filling (classified 1).code)
    (SmallUniverse.NativeDecode.filling_lawful (classified 1).code))
def F : Filling A := SmallUniverse.filling Γ
theorem hF : F.Lawful := SmallUniverse.filling_lawful Γ
attribute [local irreducible] homogeneousConcat homogeneousRefl NativeFourCellPasting.paste nativeUaLoop p F
def firstPaste := NativeFourCellPasting.paste F hF (nativeUaLoop 1) (homogeneousRefl p) p
def secondPaste := NativeFourCellPasting.paste F hF (nativeUaLoop nontrivial) (homogeneousRefl p) p
theorem actual_paste_no_erasure : IsEmpty (Term (homogeneousPath _ firstPaste secondPaste)) :=
  ⟨fun W => no_relative_three_path.false (NativePastingFaithfulness.reflectPaste F hF
    (nativeUaLoop 1) (nativeUaLoop nontrivial) (homogeneousRefl p) p W)⟩
end
end Examples.CartesianNativeDependentPastingHigher
