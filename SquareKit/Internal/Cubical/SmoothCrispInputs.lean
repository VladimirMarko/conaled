import SquareKit.Internal.Cubical.SmoothCrispArgument
import SquareKit.Internal.Cubical.SmoothDescendedAction

/-! A crisp family of motives, followed by a crisp dependent branch. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling
universe u
variable {A K : Context.{u}} {D M : Ordinary.{u}} (p : A ⟶ K) (θ : δ (V p) ⟶ D) (q : M ⟶ D)

abbrev branchType := delta (j p) ≫ θ
abbrev branches := parameter p (branchType p θ) q
abbrev last := pullback.snd p (branches p θ q)
abbrev forget := pullback.fst p (branches p θ q)
theorem last_square : IsPullback (forget p θ q) (last p θ q) p (branches p θ q) :=
  IsPullback.of_hasPullback _ _

def family := delta ((action (last_square p θ q).w).app here) ≫ θ
def datum := applyAt (last_square p θ q) (i := branchType p θ) (q := q) (𝟙 _) (Category.id_comp _)

theorem datum_over : datum p θ q ≫ q = delta (j (last p θ q)) ≫ family p θ q := by
  unfold datum family
  erw [applyAt_over, ← Category.assoc]
  have u := unit_natural (last_square p θ q).w
  exact congrArg (fun x => delta x ≫ θ) u.symm
end SquareKit.Cubical.SmoothModes.Crisp
