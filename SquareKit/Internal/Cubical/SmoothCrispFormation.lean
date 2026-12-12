import SquareKit.Internal.Cubical.SmoothCrispInputs
import SquareKit.Internal.Cubical.SmoothCrispParameters

/-! Closure of the successive parameter spaces under lawful composition. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling
universe u
variable {A K : Context.{u}} {D M : Ordinary.{u}} {p : A ⟶ K}
    {F : Composition (delta p)} (hF : F.Lawful)
    {q : M ⟶ D} (Q : LocalOperations q) (U : LocalOperations (toUnit D))

abbrev baseFilled := (Flat.Pair.stagesAt (Composition.onTrees_lawful F hF)).compose_lawful
abbrev motiveOps := U.product (toUnit _) (baseFilled hF)
abbrev motiveFilled := (Flat.Pair.stagesAt (motiveOps hF U).lawful).compose_lawful
abbrev firstFilled (D : Ordinary.{u}) :=
  Composition.pull_lawful hF (constant_square (first_square p D))

variable (θ : δ (V p) ⟶ D)

abbrev branchOps := Q.product (branchType p θ) hF
abbrev branchFilled := (Flat.Pair.stagesAt (branchOps hF Q θ).lawful).compose_lawful
abbrev lastFilled := Composition.pull_lawful hF (constant_square (last_square p θ q))

variable {g : δ K ⟶ unitContext} {G : Composition g} (hG : G.Lawful)
abbrev inputs := Composition.total_lawful (branchFilled hF Q θ) hG
abbrev inductionArgs := Composition.total_lawful (baseFilled (lastFilled (q := q) hF θ))
  (inputs hF Q θ hG)
abbrev computationArgs := Composition.total_lawful (lastFilled (q := q) hF θ) (inputs hF Q θ hG)
end SquareKit.Cubical.SmoothModes.Crisp
