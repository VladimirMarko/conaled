import SquareKit.Internal.GeometricWords
import SquareKit.Internal.Cubical.SmoothModes
import Mathlib.Combinatorics.Quiver.Path

/-! Paths in the free two-mode category, oriented by direct image. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Presheaf Internal
universe u

inductive Mode | native | mixed
namespace Mode
inductive Generator : Mode → Mode → Type
  | constant : Generator mixed native
  | point : Generator native mixed

instance : Quiver Mode := ⟨Generator⟩

def objects : Mode → Type (u+1)
  | native => Context.{u}
  | mixed => Ordinary.{u}

instance category (m : Mode) : Category.{u} (objects.{u} m) := by
  cases m <;> unfold objects <;> infer_instance

instance pullbacks (m : Mode) : HasPullbacks (objects.{u} m) := by
  cases m
  · exact inferInstanceAs (HasPullbacks Context.{u})
  · exact inferInstanceAs (HasPullbacks Ordinary.{u})

variable {i j k : Mode}
def step : (i ⟶ j) → GeometricMorphism (objects.{u} i) (objects.{u} j)
  | .constant => constantMode
  | .point => pointMode

def action : ∀ {j}, Quiver.Path i j → GeometricMorphism (objects.{u} i) (objects.{u} j)
  | _, .nil => .identity _
  | _, .cons p e => (action p).comp (step e)

theorem action_append (p : Quiver.Path i j) (q : Quiver.Path j k) :
    action.{u} (p.comp q) = (action p).comp (action q) := by
  induction q with
  | nil => exact (GeometricMorphism.comp_id _).symm
  | cons q e ih =>
    change (action (p.comp q)).comp (step e) = _
    rw [ih, GeometricMorphism.comp_assoc]
    rfl

def fixed : (m : Mode) → Context.{u} ⥤ objects.{u} m
  | native => 𝟭 _
  | mixed => constantMode.inverseImage

theorem fixed_step (e : i ⟶ j) :
    fixed.{u} j ⋙ (step e).inverseImage = fixed i := by
  cases e <;> rfl

theorem fixed_action (p : Quiver.Path i j) :
    fixed.{u} j ⋙ (action p).inverseImage = fixed i := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (fixed _ ⋙ (step e).inverseImage) ⋙ (action p).inverseImage = _
    rw [fixed_step, ih]
end Mode
end SquareKit.Cubical.SmoothModes
