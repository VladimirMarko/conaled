import SquareKit.Internal.GeometricCompose
import SquareKit.Internal.Cubical.SmoothModeAdmission

/-! The right action on every mode path retains chosen operations
and fiber bounds through the composite slice comparison. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mode
open CategoryTheory Limits Internal
universe u v
section
variable {i j k : Mode} {Y : objects.{u} k}
    (p : Quiver.Path i j) (e : j ⟶ k)
    (T : Over ((action (p.cons e)).inverseImage.obj Y))

theorem flatten_square :
    IsPullback ((action p).directComp (step e) T).inv.left ((action (p.cons e)).direct T).hom
      ((action p).twice (step e) T).hom (𝟙 Y) :=
  IsPullback.of_horiz_isIso ⟨(Over.w _).trans (Category.comp_id _).symm⟩

end
variable {i j : Mode}

def rightOps : ∀ {j} (p : Quiver.Path i j) {Y : objects.{u} j}
    {T : Over ((action p).inverseImage.obj Y)}, Admitted T → Admitted ((action p).direct T)
  | _, .nil, _, T, P => pull (T := T) ((GeometricMorphism.identity _).direct_square T) P
  | _, .cons p e, _, T, P =>
    pull (T := (action p).twice (step e) T) (flatten_square p e T)
      (stepOps e (rightOps p P))

theorem right_bound (p : Quiver.Path i j) {X : objects.{u} j} {S : Over ((action p).inverseImage.obj X)}
    (b : Bounded.{u, v} S) : Bounded.{u, v} ((action p).direct S) := by
  induction p with
  | nil => exact pull_bound (T := S) ((GeometricMorphism.identity _).direct_square S) b
  | cons p e ih =>
    exact pull_bound (T := (action p).twice (step e) S) (flatten_square p e S)
      (step_bound e (ih b))
end SquareKit.Cubical.SmoothModes.Mode
