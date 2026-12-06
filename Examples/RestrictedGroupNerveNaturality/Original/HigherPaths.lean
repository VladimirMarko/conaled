import Examples.RestrictedGroupNerveNaturality.Original.ChosenTriangle

section HigherFromBodies
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.RecoveryHigherBodies
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} {x y x' y' : Term A}
noncomputable def comparison
    (p q : Term (homogeneousPath A x y))
    (p' q' : Term (homogeneousPath A x' y'))
    (H : Term (homogeneousPath _ p' q'))
    (hp : pathApp p = pathApp p') (hq : pathApp q = pathApp q') :
    Term (homogeneousPath _ p q) := by
  have hx : x = x' := (pathApp_zero p).symm.trans
    ((congrArg (fun t => t.reindex (endpointSub Γ false)) hp).trans (pathApp_zero p'))
  have hy : y = y' := (pathApp_one p).symm.trans
    ((congrArg (fun t => t.reindex (endpointSub Γ true)) hp).trans (pathApp_one p'))
  cases hx
  cases hy
  have ep : p = p' := pathApp_injective hp
  have eq : q = q' := pathApp_injective hq
  cases ep
  cases eq
  exact H
end SquareKit.Cubical.Presheaf.RecoveryHigherBodies

end HigherFromBodies
