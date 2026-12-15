import Balanced
import Hidden
open Joint
private def label (row : Option Lean.ConstantInfo) : Lean.Name :=
  match row.map Lean.ConstantInfo.type with
  | some (Lean.Expr.forallE n ..) => n
  | _ => .anonymous

theorem changed_label :
    get tested `SquareKit.Author.binaryMeaning ≠ get hidden `SquareKit.Author.binaryMeaning := by
  intro h
  have diff : (`A : Lean.Name) = `Carrier := congrArg label h
  revert diff
  decide +kernel
