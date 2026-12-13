import Discovery

set_option autoImplicit false
set_option warningAsError true

namespace Boundary
open Discovery Recipe

private abbrev Projection := Nat × Nat → Nat

private def IsFirst (f : Projection) : Prop := ∀ x y, f (x, y) = x

-- Direct control, with the intended observation fixed independently.
example : IsFirst Prod.fst := fun _ _ => rfl

private def choices (s t : String) : List (Rule Unit) :=
  [⟨(), text s⟩, ⟨(), text t⟩]

-- Even an interpretation that demands existence of the desired map
-- can validate these rules regardless of the proposed expressions.
private def ExistsFirst (_ : Unit) := ∃ f, IsFirst f

private theorem valid (s t : String) : Valid (choices s t) ExistsFirst :=
  fun _ _ _ => ⟨Prod.fst, fun _ _ => rfl⟩

example (s t : String) : ExistsFirst () :=
  (request (choices s t) 1 ()).closed rfl ExistsFirst (valid s t)

example (s t : String) :
    let a := request (choices s t) 1 ()
    a.missing = [] ∧ a.used = [()] ∧ a.term = s :=
  ⟨rfl, rfl, rfl⟩

-- Pin the exact strings before manually replaying the expressions below.
example : (request (choices "Prod.snd" "Prod.fst") 1 ()).term = "Prod.snd" := rfl
example : (request (choices "Prod.fst" "Prod.snd") 1 ()).term = "Prod.fst" := rfl
example : (request (choices "Nat.succ" "Prod.fst") 1 ()).term = "Nat.succ" := rfl

example : Projection := Prod.snd
example : ¬ IsFirst Prod.snd := fun h => Nat.noConfusion (h 0 1)
example : Projection := by
  fail_if_success exact Nat.succ
  exact Prod.fst

end Boundary
