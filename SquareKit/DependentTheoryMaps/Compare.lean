import SquareKit.DependentTheoryMaps

namespace SquareKit.DependentTheoryMaps.Expr
variable {S : Signature}

/-- Compare the full finite argument family under each extended scope. -/
def compareRaw {V : Type} [DecidableEq S.Symbol] [DecidableEq V]
    (x y : Expr S V) : Decidable (x = y) :=
  match x, y with
  | .var a, .var b => decidable_of_iff (a = b) ⟨fun h => congrArg Expr.var h, Expr.var.inj⟩
  | .app s a, .app t b =>
    if e : s = t then by
      subst t
      letI : ∀ i, Decidable (a i = b i) := fun i => compareRaw (a i) (b i)
      exact decidable_of_iff (∀ i, a i = b i)
        ⟨fun h => congrArg (Expr.app s) (funext h), fun h => by cases h; intro; rfl⟩
    else isFalse (fun h => e (by cases h; rfl))
  | .var _, .app _ _ | .app _ _, .var _ => isFalse (by intro h; cases h)
termination_by structural x

end SquareKit.DependentTheoryMaps.Expr
