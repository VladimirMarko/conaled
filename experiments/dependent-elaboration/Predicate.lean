/-! On Lean 4.35, an alias for the codomain can obstruct substitution.
The predicate need not mention the equality witness. -/
namespace PredicateTrial

abbrev Truth := Prop
abbrev AsProp (P : Nat → Truth) (n : Nat) : Prop := P n

example (P : Nat → Truth) (n m : Nat) (e : n = m) (a : P n) : P m := by
  fail_if_success subst e
  exact Eq.mp (congrArg P e) a

example (P : Nat → Truth) (n m : Nat) (e : n = m) (a : P n) : P m := by
  change AsProp P m
  subst e
  exact a

example (P : Nat → Prop) (n m : Nat) (e : n = m) (a : P n) : P m := by
  subst e
  exact a

end PredicateTrial
