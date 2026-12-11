import SquareKit.Internal.Cubical.CartesianDependentFixedBasePasting
import SquareKit.Internal.Cubical.CartesianDependentFourCellPasting
import SquareKit.Internal.Cubical.CartesianDependentSquareInput

/-! A four-cell consumer of arbitrary supplied dependent source and naturality squares.
The chosen associators are constructed by the native model. The full paste and
mapped comparison reconstruct from their base and dependent components. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.CartesianNativeDependentPasting
open CategoryTheory SquareKit.Cubical.Cartesian
universe u
attribute [local irreducible] homogeneousConcat NativeFourCellPasting.paste NativeFourCellPasting.imageComparison
variable {Γ : Context.{u}} {A : Family Γ} (E : Family (total A))
    {a b c d : Term (sigma A E)} {p₀ p₁ : Term (homogeneousPath (sigma A E) a b)}
    {q₀ q₁ : Term (homogeneousPath (sigma A E) b c)}
    (H : Term (homogeneousPath (homogeneousPath A (sigmaFst a) (sigmaFst b))
      (homogeneousPathMap (PropositionExtension.first E) p₀) (homogeneousPathMap (PropositionExtension.first E) p₁)))
    (S : Term (reindex (reindex E (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
      (pair (𝟙 _) (RelativeComparison.squareBody H))))
    (Sl : HEq (Term.reindex S (endpointSub (total (interval Γ)) false))
      (sigmaSnd (B := reindex E (liftSub A (projection (interval Γ)))) (Term.reindex a (projection (interval Γ)))))
    (Sr : HEq (Term.reindex S (endpointSub (total (interval Γ)) true))
      (sigmaSnd (B := reindex E (liftSub A (projection (interval Γ)))) (Term.reindex b (projection (interval Γ)))))
    (S₀ : HEq (Term.reindex S (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
      (sigmaSnd (B := reindex E (liftSub A (projection (interval Γ)))) (pathApp p₀)))
    (S₁ : HEq (Term.reindex S (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
      (sigmaSnd (B := reindex E (liftSub A (projection (interval Γ)))) (pathApp p₁)))
    (N : Term (homogeneousPath (homogeneousPath A (sigmaFst b) (sigmaFst c))
      (homogeneousPathMap (PropositionExtension.first E) q₀) (homogeneousPathMap (PropositionExtension.first E) q₁)))
    (T : Term (reindex (reindex E (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
      (pair (𝟙 _) (RelativeComparison.squareBody N))))
    (Tl : HEq (Term.reindex T (endpointSub (total (interval Γ)) false))
      (sigmaSnd (B := reindex E (liftSub A (projection (interval Γ)))) (Term.reindex b (projection (interval Γ)))))
    (Tr : HEq (Term.reindex T (endpointSub (total (interval Γ)) true))
      (sigmaSnd (B := reindex E (liftSub A (projection (interval Γ)))) (Term.reindex c (projection (interval Γ)))))
    (T₀ : HEq (Term.reindex T (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
      (sigmaSnd (B := reindex E (liftSub A (projection (interval Γ)))) (pathApp q₀)))
    (T₁ : HEq (Term.reindex T (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
      (sigmaSnd (B := reindex E (liftSub A (projection (interval Γ)))) (pathApp q₁)))
    (r : Term (homogeneousPath (sigma A E) c d))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    {Z : Family Γ} (D : Family (total Z)) (f : A ⟶ Z) (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FZ : Filling Z) (hFZ : FZ.Lawful) (FD : Filling D) (hFD : FD.Lawful)
theorem reconstruct : sigmaIntro (DependentFourCellPasting.baseSquare E FA hFA (DependentSquareInput.cell E H S Sl Sr S₀ S₁) (DependentSquareInput.cell E
    N T Tl Tr T₀ T₁) r)
    (DependentFourCellPasting.square E FA hFA FE hFE (DependentSquareInput.cell E H S Sl Sr S₀ S₁) (DependentSquareInput.cell E N T Tl Tr T₀ T₁) r) =
    NativeFourCellPasting.square (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (DependentSquareInput.cell E H S Sl Sr S₀ S₁)
        (DependentSquareInput.cell E N T Tl Tr T₀ T₁) r :=
  DependentFourCellPasting.reconstruct E FA hFA FE hFE (DependentSquareInput.cell E H S Sl Sr S₀ S₁) (DependentSquareInput.cell E N T Tl Tr T₀ T₁) r
theorem mapped_reconstruct : sigmaIntro
    (DependentFourCellPasting.Image.baseComparison E f FA hFA FE hFE FZ hFZ (DependentSquareInput.cell E H S Sl Sr S₀ S₁) (DependentSquareInput.cell E N T
        Tl Tr T₀ T₁) r)
    (DependentFourCellPasting.Image.dependentComparison E D f m FA hFA FE hFE FZ hFZ FD hFD (DependentSquareInput.cell E H S Sl Sr S₀ S₁)
        (DependentSquareInput.cell E N T Tl Tr T₀ T₁) r) =
    RelativeComparison.threeBody (NativeFourCellPasting.imageComparison (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
        (DependentSquareInput.cell E H S Sl Sr S₀ S₁) (DependentSquareInput.cell E N T Tl Tr T₀ T₁) r (DependentMappedPasting.totalMap E D f m)
        (sigmaFilling FZ hFZ FD) (sigmaFilling_lawful FZ hFZ FD hFD)) :=
  DependentFourCellPasting.Image.reconstruct E D f m FA hFA FE hFE FZ hFZ FD hFD (DependentSquareInput.cell E H S Sl Sr S₀ S₁) (DependentSquareInput.cell
      E N T Tl Tr T₀ T₁) r
end Examples.CartesianNativeDependentPasting

namespace Examples.CartesianNativeDependentPasting.FixedBase
open CategoryTheory SquareKit.Cubical.Cartesian
open SquareKit.Cubical.Cartesian.DependentPasting
universe u
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A)) (C : Family (total B))
    (F : Filling A) (hF : F.Lawful) (K : Filling B) (hK : K.Lawful)
    (L : Filling C) (hL : L.Lawful) (H : Filling B) (hH : H.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber (sigma B C) a)) (y : Term (fiber (sigma B C) b))
    (z : Term (fiber (sigma B C) c))
    (P : Term (line (sigma B C) p)) (Q : Term (line (sigma B C) q))
    (P₀ : Term.reindex P (endpointSub Γ false) = Term.convert (line_zero (sigma B C) p).symm x)
    (P₁ : Term.convert (line_one (sigma B C) p) (Term.reindex P (endpointSub Γ true)) = y)
    (Q₀ : Term.reindex Q (endpointSub Γ false) = Term.convert (line_zero (sigma B C) q).symm y)
    (Q₁ : Term.convert (line_one (sigma B C) q) (Term.reindex Q (endpointSub Γ true)) = z)

/-- Forget one dependent fiber component, retaining an independent target filling. -/
noncomputable def projectionComparison := DependentMappedPasting.FixedBase.totalCell
  (sigma B C) B (PropositionExtension.first C) F hF
  (sigmaFilling K hK L) (sigmaFilling_lawful K hK L hL) H hH p q x y z P Q P₀ P₁ Q₀ Q₁

theorem projection_base : Term.map (Functor.whiskerLeft
    (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements
    (PropositionExtension.first B))
    (RelativeComparison.squareBody (projectionComparison B C F hF K hK L hL H hH
      p q x y z P Q P₀ P₁ Q₀ Q₁)) =
    RelativeComparison.squareBody (homogeneousRefl (homogeneousConcat F hF p q)) :=
  DependentMappedPasting.FixedBase.base_computation (sigma B C) B (PropositionExtension.first C)
    F hF (sigmaFilling K hK L) (sigmaFilling_lawful K hK L hL) H hH p q x y z P Q P₀ P₁ Q₀ Q₁

theorem projection_dependent_recovery : HEq (sigmaSnd
    (B := reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (Term.reindex (RelativeComparison.squareBody
      (projectionComparison B C F hF K hK L hL H hH p q x y z P Q P₀ P₁ Q₀ Q₁))
      (swapIntervals Γ)))
    (pathApp (DependentMappedPasting.FixedBase.cell (sigma B C) B (PropositionExtension.first C)
      F hF (sigmaFilling K hK L) (sigmaFilling_lawful K hK L hL) H hH p q x y P Q P₀ P₁ Q₀)) := by
  unfold projectionComparison
  rw [DependentMappedPasting.FixedBase.totalCell_body]
  rfl

end Examples.CartesianNativeDependentPasting.FixedBase
