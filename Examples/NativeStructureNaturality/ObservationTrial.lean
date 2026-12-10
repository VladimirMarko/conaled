import Examples.RestrictedGroupNerveNaturality.Original.HigherPaths
import Examples.RestrictedGroupNerveNaturality.Cartesian.RightInverseComparison

/- A dependent observation suffices to retag any further dependent relation.
No naturality or path operation is assumed. -/
set_option autoImplicit false
universe u v w z
namespace Examples.NativeStructureNaturality.ObservationTrial
variable {A : Sort u} {B : Sort v} (P : A → A → Sort w)
variable (observe : ∀ {a b}, P a b → B) (left right : B → A)
variable (left_observe : ∀ {a b} (p : P a b), left (observe p) = a)
variable (right_observe : ∀ {a b} (p : P a b), right (observe p) = b)
variable (injective : ∀ {a b} (p q : P a b), observe p = observe q → p = q)
def transfer (C : ∀ {a b}, P a b → P a b → Sort z)
    {a b a' b' : A} (p q : P a b) (p' q' : P a' b')
    (h : C p' q') (hp : observe p = observe p') (hq : observe q = observe q') : C p q := by
  have ha : a = a' := (left_observe p).symm.trans ((congrArg left hp).trans (left_observe p'))
  have hb : b = b' := (right_observe p).symm.trans ((congrArg right hp).trans (right_observe p'))
  cases ha
  cases hb
  cases injective p p' hp
  cases injective q q' hq
  exact h
end Examples.NativeStructureNaturality.ObservationTrial

namespace Examples.NativeStructureNaturality.ObservationTrial.Presheaf
open CategoryTheory SquareKit.Cubical.Presheaf
variable {Γ : Context.{u}} {A : Family Γ} {x y x' y' : Term A}
noncomputable def comparison
    (p q : Term (homogeneousPath A x y))
    (p' q' : Term (homogeneousPath A x' y'))
    (H : Term (homogeneousPath _ p' q'))
    (hp : pathApp p = pathApp p') (hq : pathApp q = pathApp q') :
    Term (homogeneousPath _ p q) :=
  Examples.NativeStructureNaturality.ObservationTrial.transfer (fun a b => Term (homogeneousPath A a b))
    (fun p => pathApp p)
    (fun t => Term.reindex t (endpointSub Γ false))
    (fun t => Term.reindex t (endpointSub Γ true))
    (fun p => pathApp_zero p) (fun p => pathApp_one p)
    (fun _ _ h => pathApp_injective h)
    (fun p q => Term (homogeneousPath _ p q)) p q p' q' H hp hq
end Examples.NativeStructureNaturality.ObservationTrial.Presheaf

namespace Examples.NativeStructureNaturality.ObservationTrial.Cartesian
open CategoryTheory SquareKit.Cubical.Cartesian
variable {Γ : Context.{u}} {A : Family Γ} {x y x' y' : Term A}
noncomputable def comparison
    (p q : Term (homogeneousPath A x y))
    (p' q' : Term (homogeneousPath A x' y'))
    (H : Term (homogeneousPath _ p' q'))
    (hp : pathApp p = pathApp p') (hq : pathApp q = pathApp q') :
    Term (homogeneousPath _ p q) :=
  Examples.NativeStructureNaturality.ObservationTrial.transfer (fun a b => Term (homogeneousPath A a b))
    (fun p => pathApp p)
    (fun t => Term.reindex t (endpointSub Γ false))
    (fun t => Term.reindex t (endpointSub Γ true))
    (fun p => pathApp_zero p) (fun p => pathApp_one p)
    (fun _ _ h => pathApp_injective h)
    (fun p q => Term (homogeneousPath _ p q)) p q p' q' H hp hq
end Examples.NativeStructureNaturality.ObservationTrial.Cartesian
