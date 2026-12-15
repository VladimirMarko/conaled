import Applications.Orbifolds.WeilAxes
import SquareKit.WeilDual
import Examples.FormalOpen
import Examples.OrdinaryOpenDescent

/-! Joint covers and a mixed arrow through the dual comparison. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace Examples.WeilRestriction
open CategoryTheory SquareKit SmoothAlgebra EuclideanOpen SmoothPresentationSite
open SquareKit.FormalOpen WeilTensor OrdinaryOpenDescent

def pair : Fin 2 → freeAlgebra 1 := ![g,h]

theorem joint : Covers line pair := by
  intro x
  by_cases hx : x.val 0 = 0
  · refine ⟨1,?_⟩
    change x.val 0 - 1 ≠ 0
    rw [hx]
    norm_num
  · exact ⟨0,hx⟩

theorem proper (i : Fin 2) : ¬ Covers line (fun _ : Unit => pair i) := by
  intro hc
  fin_cases i
  · obtain ⟨_,hx⟩ := hc ⟨fun _ => 0,one_ne_zero⟩
    exact hx rfl
  · obtain ⟨_,hx⟩ := hc ⟨fun _ => 1,one_ne_zero⟩
    exact hx (sub_self (1 : ℝ))

variable {B : Code} (b : Nilpotent.Augmentation (Carrier B))

example : Sieve.ofArrows (fun i => underlying.obj (thickening (subdomain line (pair i)) B b))
    (fun i => underlying.map (change b (subInclusion line (pair i)))) ∈
    SmoothOpenSite.topology (underlying.obj (thickening line B b)) :=
  WeilTensor.covering b line pair joint

example : Sieve.ofArrows (fun i => underlying.obj (thickening (subdomain emptyDomain (emptyFamily i)) B b))
    (fun i => underlying.map (change b (subInclusion emptyDomain (emptyFamily i)))) ∈
    SmoothOpenSite.topology (underlying.obj (thickening emptyDomain B b)) :=
  WeilTensor.covering b emptyDomain emptyFamily empty_covers

open Orbifolds.FormalTangents in
abbrev e := dualComparison (squareZero ℝ) (presentation ℝ) line

example : reduction.map (e.inv ≫ Examples.FormalOpen.displaced) =
    reduction.map (projection (Orbifolds.WeilAxes.axis line)) := by
  rw [Functor.map_comp,Examples.FormalOpen.same_reduction,← Functor.map_comp]
  congr 1
  exact (Iso.inv_comp_eq e).mpr (dual_base _ _ _).symm

example : e.inv ≫ Examples.FormalOpen.displaced ≠ projection (Orbifolds.WeilAxes.axis line) := by
  intro eq
  exact Examples.FormalOpen.mixed_ne (((Iso.inv_comp_eq e).mp eq).trans (dual_base _ _ _))

open Orbifolds.WeilAxes Orbifolds.FormalTangents in
example (U : Domain) (x y : plane U ⟶ Orbifolds.FormalTangents.line)
    (hl : leg U leftAxis ≫ x = leg U leftAxis ≫ y)
    (hr : leg U rightAxis ≫ x = leg U rightAxis ≫ y) : x = y := by
  apply (comparison U).injective
  apply Subtype.ext
  rw [legs,legs,hl,hr]

example {U V : Domain} (r : U ⟶ V) : reduction.map (change b r) = r :=
  reduced_of_over _ _ (change_base b r)

end Examples.WeilRestriction
