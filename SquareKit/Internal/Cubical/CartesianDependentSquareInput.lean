import SquareKit.Internal.Cubical.CartesianNativeHigherPathBodies
import SquareKit.Internal.Cubical.CartesianDependentPathAssociativity

/-! Assembly of a supplied dependent square with its four boundary sections.
The resulting native square recovers both supplied components. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Cartesian.DependentSquareInput
open CategoryTheory
universe u
private theorem pair_eq {Ξ : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (t : Term (sigma X Y)) (b : Term X) (s : Term (reindex Y (pair (𝟙 _) b)))
    (hb : b = sigmaFst t) (hs : HEq s (sigmaSnd t)) : sigmaIntro b s = t := by
  cases hb
  cases eq_of_heq hs
  rfl
private theorem second_of_pair {Ξ : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (t : Term (sigma X Y)) (b : Term X) (s : Term (reindex Y (pair (𝟙 _) b)))
    (h : t = sigmaIntro b s) : HEq (sigmaSnd t) s := by cases h; rfl
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A))
    {a b : Term (sigma A B)} {p q : Term (homogeneousPath (sigma A B) a b)}
    (H : Term (homogeneousPath (homogeneousPath A (sigmaFst a) (sigmaFst b))
      (homogeneousPathMap (PropositionExtension.first B) p) (homogeneousPathMap (PropositionExtension.first B) q)))
    (S : Term (reindex (reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
      (pair (𝟙 _) (RelativeComparison.squareBody H))))
    (Sl : HEq (Term.reindex S (endpointSub (total (interval Γ)) false))
      (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ)))) (Term.reindex a (projection (interval Γ)))))
    (Sr : HEq (Term.reindex S (endpointSub (total (interval Γ)) true))
      (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ)))) (Term.reindex b (projection (interval Γ)))))
    (S₀ : HEq (Term.reindex S (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
      (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ)))) (pathApp p)))
    (S₁ : HEq (Term.reindex S (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
      (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ)))) (pathApp q)))
noncomputable def totalBody : Term (sigma (reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))) :=
  sigmaIntro (RelativeComparison.squareBody H) S
include Sl in
theorem total_left : Term.reindex (totalBody B H S) (endpointSub (total (interval Γ)) false) =
    Term.reindex a (projection (interval Γ)) :=
  pair_eq (X := reindex A (projection (interval Γ))) (Y := reindex B (liftSub A (projection (interval Γ))))
    (Term.reindex a (projection (interval Γ))) (Term.reindex (RelativeComparison.squareBody H) (endpointSub (total (interval Γ)) false)) (Term.reindex S
        (endpointSub (total (interval Γ)) false))
    (RelativeComparison.squareBody_start H) Sl
include Sr in
theorem total_right : Term.reindex (totalBody B H S) (endpointSub (total (interval Γ)) true) =
    Term.reindex b (projection (interval Γ)) :=
  pair_eq (X := reindex A (projection (interval Γ))) (Y := reindex B (liftSub A (projection (interval Γ))))
    (Term.reindex b (projection (interval Γ))) (Term.reindex (RelativeComparison.squareBody H) (endpointSub (total (interval Γ)) true)) (Term.reindex S
        (endpointSub (total (interval Γ)) true))
    (RelativeComparison.squareBody_finish H) Sr
include S₀ in
theorem total_zero : Term.reindex (totalBody B H S) (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    pathApp p :=
  pair_eq (X := reindex A (projection (interval Γ))) (Y := reindex B (liftSub A (projection (interval Γ))))
    (pathApp p) (Term.reindex (RelativeComparison.squareBody H) (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) (Term.reindex S (liftSub
        (interval (total (interval Γ))) (endpointSub Γ false)))
    (RelativeComparison.squareBody_zero H) S₀
include S₁ in
theorem total_one : Term.reindex (totalBody B H S) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp q :=
  pair_eq (X := reindex A (projection (interval Γ))) (Y := reindex B (liftSub A (projection (interval Γ))))
    (pathApp q) (Term.reindex (RelativeComparison.squareBody H) (liftSub (interval (total (interval Γ))) (endpointSub Γ true))) (Term.reindex S (liftSub
        (interval (total (interval Γ))) (endpointSub Γ true)))
    (RelativeComparison.squareBody_one H) S₁
noncomputable def cell : Term (homogeneousPath (homogeneousPath (sigma A B) a b) p q) :=
  RelativeComparison.ofSquareBody (totalBody B H S)
    (total_left B H S Sl) (total_right B H S Sr) (total_zero B H S S₀) (total_one B H S S₁)
theorem cell_body : RelativeComparison.squareBody (cell B H S Sl Sr S₀ S₁) = totalBody B H S :=
  RelativeComparison.squareBody_ofSquareBody _ _ _ _ _
theorem first : sigmaFst (B := reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (RelativeComparison.squareBody (cell B H S Sl Sr S₀ S₁)) = RelativeComparison.squareBody H :=
  congrArg (sigmaFst (B := reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))
    (cell_body B H S Sl Sr S₀ S₁)
theorem second : HEq (sigmaSnd (B := reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (RelativeComparison.squareBody (cell B H S Sl Sr S₀ S₁))) S :=
  second_of_pair _ _ _ (cell_body B H S Sl Sr S₀ S₁)
end SquareKit.Cubical.Cartesian.DependentSquareInput
