import Applications.Matroid.TrellisRatio

/-! # A factor of thirteen with one additional dimension -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidTrellisRatio
open Applications.Matroid FieldPlucker CodeTrellis TrellisOrder Planes SyndromeDecoder
open scoped Classical

abbrev Labels := Label 9 (2^39)
abbrev Order := Labels ≃ Fin (Fintype.card Labels)

theorem width : IsLeast (Set.range (fun p : Order =>
    orderWidth p.symm (dependencySpace (columns 9 (2^39))))) 18 :=
  minimum_width 9 _ (by decide)

theorem wider : orderWidth (wide 9 (2^39)).symm (dependencySpace (columns 9 (2^39))) = 19 :=
  wide_width _ _ (by decide) (by decide) rfl

theorem thirteen (p layout : Order) (fee : Labels → Bit → ℤ)
    (hp : orderWidth p.symm (dependencySpace (columns 9 (2^39))) = 18) :
    13 * tests layout (columns 9 (2^39)) fee (List.ofFn (wide 9 (2^39)).symm) <
      tests layout (columns 9 (2^39)) fee (List.ofFn p.symm) :=
  savings 9 _ (by decide) 13 (by decide) rfl p layout fee hp

end Examples.MatroidTrellisRatio
