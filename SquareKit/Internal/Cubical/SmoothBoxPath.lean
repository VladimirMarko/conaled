import SquareKit.Internal.Cubical.SmoothRuleInstance
import SquareKit.Internal.Cubical.SmoothCrispTriple

/-! Apply the fixed identity rule to paths in Flat at the generic first
endpoint. Retain the classifying square and computation line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Marked
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K L : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) {π : K ⟶ L} (E : AtType π (projection p q a) M.reflIndex)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (c : Extension (Flat.box p) (source q a))

abbrev boxPaths := singleton (intro_over p M.point)

def boxOps : LocalOperations M.boxPaths.display :=
  let V : LocalOperations (Flat.display p) := ⟨_, Flat.filled P.lawful, patch p⟩
  V.paths M.boxPaths

include s in
theorem box_small : SmallFibers.{u+1,u} M.boxPaths.display :=
  Vertical.small_fibers (SmallFibers.pull (Flat.small s)
    (IsPullback.of_hasPullback (Flat.display p) (Flat.display p)))

abbrev Branch (b : δ K ⟶ M.boxPaths.total) :=
  E.Result (M.boxOps P) (M.box_small s) (Flat.inner c ≫ c.display) b

theorem box_path :
    ∃ b : δ K ⟶ M.boxPaths.total, b ≫ M.boxPaths.display = introMap p x ∧
      M.boxPaths.line b = Line.const (introMap p x) ∧ Nonempty (M.Branch E P s c b) := by
  obtain ⟨b, h, t⟩ := refl_point (intro_over p M.point)
  have u : (delta M.reflIndex ≫ Flat.inner c) ≫ c.display = introMap p x :=
    boxed_point c.unit_square M.refl_over
  exact ⟨b, h, t, E.run (M.boxOps P) (M.box_small s)
    (h.trans (u.symm.trans (Category.assoc _ _ _)))⟩

end SquareKit.Cubical.SmoothModes.Crisp.Marked
