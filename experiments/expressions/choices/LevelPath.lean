import Path
import Check

namespace AuthorSource
open Auxiliary SquareKit.Internal

theorem focus_symbols (s : CoreSyntax.Symbols) (p : List Side) (e : E) :
    focus p (e.mapSymbols s) = (focus p e).map (·.mapSymbols s) := by
  induction p generalizing e with
  | nil => rfl
  | cons d p ih =>
    cases d <;> cases e <;> first | rfl | exact ih _

theorem explicit_focus {g t v} (ok : Occurrence.checkTerm Occurrence.explicit g t v = true)
    (p : List Side) :
    (CoreSyntax.Expr.ofLean v).bind (focus p) =
      ((localTerm p [] t).bind fun ⟨ys,u⟩ => resolve g ys u).map
        (·.mapSymbols ⟨id, Occurrence.choice⟩) := by
  obtain ⟨e, b, r, h, eq⟩ := Occurrence.checked ok
  cases h
  rw [eq, lookup_resolves r .nil]
  exact focus_symbols _ _ _

private theorem lift_slot :
    (CoreSyntax.Expr.ofLean (Occurrence.liftField `A)).bind (focus [.body, .fn]) =
      some (.const `SquareKit.Author.viaLift [.zero, .succ .zero]) := rfl

private theorem changed_level :
    (CoreSyntax.Expr.ofLean (Occurrence.liftField `A)).bind (focus [.body, .fn]) ≠
      some (.const `SquareKit.Author.viaLift [.zero, .zero]) := by
  rw [lift_slot]
  decide +kernel

private def nested : E :=
  app4 (.const `SquareKit.Author.pickAtSL []) (.bvar 3) (.bvar 2) (.bvar 1)
    (app4 (.const `SquareKit.Author.pickAtLS []) (.bvar 2) (.bvar 3) (.bvar 0) (.bvar 1))
where
  app4 (head a b x y : E) : E := .app (.app (.app (.app head a) b) x) y

private theorem ordered_levels :
    (Occurrence.explicit nested).bind (focus [.fn, .fn, .fn, .fn]) =
      some (.const `SquareKit.Author.pickAt [.zero, .succ .zero]) ∧
    (Occurrence.explicit nested).bind (focus [.arg, .fn, .fn, .fn, .fn]) =
      some (.const `SquareKit.Author.pickAt [.succ .zero, .zero]) := by
  decide +kernel

end AuthorSource
