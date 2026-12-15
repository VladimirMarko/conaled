import SquareKit.Internal.CoreSymbols

namespace LevelChoices
open SquareKit.Internal.CoreSyntax
open Lean (Level)

def universal (u : Level) : Expr := .all (.sort u) (.bvar 0)

theorem universal_type (u : Level) :
    HasType [] (universal u) (.sort (.imax (.succ u) u)) :=
  .pi .sort (.var .zero)

theorem raw_specialization :
    HasType [] (universal .zero) (.sort (.imax (.succ .zero) .zero)) :=
  (universal_type (.param `u)).replaceLevels (fun _ => .zero)

theorem no_conversion : ¬HasType [] (universal .zero) (.sort .zero) := by
  intro h
  cases h

def resultLevel := Level.imax (.succ (.param `u)) (.param `u)

example : replaceParams (fun _ => .zero) resultLevel = .imax (.succ .zero) .zero := rfl

theorem simplified_result (f : Level → Level)
    (h : f (.param `u) = .zero) (k : f resultLevel = .zero) :
    let s := Symbols.universes f
    ¬HasType [] ((universal (.param `u)).mapSymbols s) ((Expr.sort resultLevel).mapSymbols s) := by
  dsimp only [universal, Expr.mapSymbols, Symbols.universes]
  rw [h,k]
  exact no_conversion

example (u : Lean.Level) (v : Lean.Level) :
    let t := Expr.lam (.sort u) (.app (.bvar 1) (.bvar 1))
    let σ := fun (_ : Nat) => Expr.app (.const `chosen [u,v]) (.bvar 0)
    let k := Expr.app (.const `chosen [u,v]) (.bvar 1)
    t.subst σ = .lam (.sort u) (.app k k) := rfl

end LevelChoices
