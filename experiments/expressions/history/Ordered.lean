import Mark

namespace AuthorSource.History
open Lean

private def double : Mark :=
  .app (.fixed `pick [.zero,.succ .zero]) (.fixed `pick [.succ .zero,.zero])

private theorem exact_levels : double.render [] =
    some (.app (.const `pick [.zero,.succ .zero]) (.const `pick [.succ .zero,.zero]),[]) := rfl

private theorem exchanged :
    ¬ Names [] double (.app (.const `pick [.succ .zero,.zero]) (.const `pick [.zero,.succ .zero])) := by
  intro h
  cases h with
  | app f _ => cases f

private theorem ordered_owners :
    (Mark.app (.slot "cb") (.slot "t")).render ["t","other","cb"] =
      some (.app (.bvar 2) (.bvar 0),[(2,"cb"),(0,"t")]) := by decide +kernel

end AuthorSource.History
