import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Group.Int.Defs
import SquareKit.Internal.Cubical.GroupoidNerve
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.ThreeArrows
variable {G : Type} [CommGroup G] (a b : G)
def square : GroupSystem G (Bool × Bool) :=
  GroupSystem.ofPotential (fun v => (if v.1 then a else 1) * (if v.2 then b else 1))

theorem horizontal (k : Bool) :
    (square a b).reindex (fun i => (i,k)) = GroupNerve.loop a := by
  apply GroupSystem.ext
  funext i j
  cases k <;> cases i <;> cases j <;>
    simp [square, GroupSystem.reindex, GroupSystem.ofPotential, GroupNerve.loop,
      mul_comm, mul_assoc]

theorem vertical (k : Bool) :
    (square a b).reindex (fun i => (k,i)) = GroupNerve.loop b := by
  apply GroupSystem.ext
  funext i j
  cases k <;> cases i <;> cases j <;>
    simp [square, GroupSystem.reindex, GroupSystem.ofPotential, GroupNerve.loop,
      mul_comm, mul_assoc]

theorem reverse : (square a b).reindex Prod.swap = square b a := by
  unfold square
  change GroupSystem.ofPotential (fun v : Bool × Bool =>
    (if v.2 then a else 1) * (if v.1 then b else 1)) = _
  exact congrArg GroupSystem.ofPotential (funext fun _ => mul_comm _ _)

theorem detectable (ha : a ≠ 1) : square a b ≠ square 1 b := by
  intro h
  have e := congrArg (fun s : GroupSystem G (Bool × Bool) =>
    (s.reindex (fun i => (i,false))).arrow false true) h
  simp only [horizontal, GroupNerve.loop_arrow] at e
  exact ha e

theorem corners (v : Bool × Bool) :
    (square a b).reindex (fun _ : Vertex 0 => v) =
      (square 1 1 : GroupSystem G _).reindex (fun _ : Vertex 0 => v) :=
  (GroupNerve.zero_subsingleton G).elim _ _

theorem mapped {H : Type} [CommGroup H] (f : G →* H) :
    (square a b).map f = square (f a) (f b) := by
  apply GroupSystem.ext
  funext v w
  simp [GroupSystem.map, square, GroupSystem.ofPotential, apply_ite f]
example : square (Multiplicative.ofAdd (1 : ℤ)) (Multiplicative.ofAdd (1 : ℤ)) ≠
    square 1 (Multiplicative.ofAdd (1 : ℤ)) :=
  detectable _ _ (by decide)

end SquareKit.Cubical.Cartesian.ThreeArrows
