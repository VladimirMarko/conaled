import SquareKit.Internal.Cubical.CartesianNativePathAssociativity
import SquareKit.Internal.Cubical.CartesianNativePathWhiskering
/-! Four-cell selected pasting and comparison with the paste of its actual mapped images. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.NativeFourCellPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c d : Term A}
    {p₀ p₁ : Term (homogeneousPath A a b)} {q₀ q₁ : Term (homogeneousPath A b c)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath A b c) q₀ q₁))
    (r : Term (homogeneousPath A c d))
noncomputable def paste : Term (homogeneousPath (homogeneousPath A a d)
    (homogeneousConcat F hF p₀ (homogeneousConcat F hF q₀ r))
    (homogeneousConcat F hF p₁ (homogeneousConcat F hF q₁ r))) := by
  let K := pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  have hK := pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  let C₁ := NativeWhiskering.right F hF H (homogeneousConcat F hF q₀ r)
  let C₂ := NativeAssociativity.associator F hF p₁ q₀ r
  let C₃ := NativeWhiskering.right F hF (NativeWhiskering.left F hF p₁ N) r
  let C₄ := homogeneousReverse K hK (NativeAssociativity.associator F hF p₁ q₁ r)
  exact homogeneousConcat K hK (homogeneousConcat K hK (homogeneousConcat K hK C₁ C₂) C₃) C₄
noncomputable def square := RelativeComparison.squareBody (paste F hF H N r)
theorem square_left : Term.reindex (square F hF H N r) (endpointSub (total (interval Γ)) false) =
    Term.reindex a (projection (interval Γ)) := RelativeComparison.squareBody_start _
theorem square_right : Term.reindex (square F hF H N r) (endpointSub (total (interval Γ)) true) =
    Term.reindex d (projection (interval Γ)) := RelativeComparison.squareBody_finish _
theorem square_zero : Term.reindex (square F hF H N r)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    pathApp (homogeneousConcat F hF p₀ (homogeneousConcat F hF q₀ r)) :=
  RelativeComparison.squareBody_zero _
theorem square_one : Term.reindex (square F hF H N r)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp (homogeneousConcat F hF p₁ (homogeneousConcat F hF q₁ r)) :=
  RelativeComparison.squareBody_one _
end SquareKit.Cubical.Cartesian.NativeFourCellPasting

namespace SquareKit.Cubical.Cartesian.NativePastingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c d e : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (r : Term (homogeneousPath A c d)) (s : Term (homogeneousPath A d e))
noncomputable def three : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f d))
    (homogeneousPathMap f (homogeneousConcat F hF (homogeneousConcat F hF p q) r))
    (homogeneousConcat G hG (homogeneousConcat G hG (homogeneousPathMap f p)
      (homogeneousPathMap f q)) (homogeneousPathMap f r))) :=
  homogeneousConcat
    (pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d))
    (pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d))
    (PathMapCoherence.concat F hF G hG f (homogeneousConcat F hF p q) r)
    (NativeWhiskering.right G hG (PathMapCoherence.concat F hF G hG f p q) (homogeneousPathMap f r))
noncomputable def four : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f e))
    (homogeneousPathMap f (homogeneousConcat F hF (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s))
    (homogeneousConcat G hG (homogeneousConcat G hG (homogeneousConcat G hG (homogeneousPathMap f p)
      (homogeneousPathMap f q)) (homogeneousPathMap f r)) (homogeneousPathMap f s))) :=
  homogeneousConcat
    (pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f e))
    (pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f e))
    (PathMapCoherence.concat F hF G hG f (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s)
    (NativeWhiskering.right G hG (three f F hF G hG p q r) (homogeneousPathMap f s))
end SquareKit.Cubical.Cartesian.NativePastingComparison

namespace SquareKit.Cubical.Cartesian.NativeFourCellPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c d : Term A}
    {p₀ p₁ : Term (homogeneousPath A a b)} {q₀ q₁ : Term (homogeneousPath A b c)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath A b c) q₀ q₁))
    (r : Term (homogeneousPath A c d))
noncomputable def imagePaste {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :=
  let K := pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  let hK := pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  let L := pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d)
  let hL := pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d)
  let k := DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) a d
  let C₁ := NativeWhiskering.right F hF H (homogeneousConcat F hF q₀ r)
  let C₂ := NativeAssociativity.associator F hF p₁ q₀ r
  let C₃ := NativeWhiskering.right F hF (NativeWhiskering.left F hF p₁ N) r
  let C₄ := homogeneousReverse K hK (NativeAssociativity.associator F hF p₁ q₁ r)
  homogeneousConcat L hL
    (homogeneousConcat L hL
      (homogeneousConcat L hL (homogeneousPathMap k C₁) (homogeneousPathMap k C₂))
      (homogeneousPathMap k C₃)) (homogeneousPathMap k C₄)

noncomputable def imageComparison {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :=
  let K := pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  let hK := pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  let L := pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d)
  let hL := pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d)
  let k := DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) a d
  let C₁ := NativeWhiskering.right F hF H (homogeneousConcat F hF q₀ r)
  let C₂ := NativeAssociativity.associator F hF p₁ q₀ r
  let C₃ := NativeWhiskering.right F hF (NativeWhiskering.left F hF p₁ N) r
  let C₄ := homogeneousReverse K hK (NativeAssociativity.associator F hF p₁ q₁ r)
  NativePastingComparison.four k K hK L hL C₁ C₂ C₃ C₄

theorem imageComparison_source {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (pathApp (imageComparison F hF H N r f G hG)) (endpointSub Γ false) =
    homogeneousPathMap (DependentPathMapping.map
      (Functor.whiskerLeft (projection (interval Γ)).mapElements f) a d) (paste F hF H N r) :=
  pathApp_zero _
theorem imageComparison_target {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (pathApp (imageComparison F hF H N r f G hG)) (endpointSub Γ true) =
    imagePaste F hF H N r f G hG := pathApp_one _
noncomputable def imageSquare {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :=
  RelativeComparison.squareBody (imageComparison F hF H N r f G hG)
theorem imageSquare_left {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (imageSquare F hF H N r f G hG) (endpointSub (total (interval Γ)) false) =
    Term.reindex (homogeneousPathMap f (homogeneousConcat F hF p₀ (homogeneousConcat F hF q₀ r)))
      (projection (interval Γ)) := RelativeComparison.squareBody_start _
theorem imageSquare_right {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (imageSquare F hF H N r f G hG) (endpointSub (total (interval Γ)) true) =
    Term.reindex (homogeneousPathMap f (homogeneousConcat F hF p₁ (homogeneousConcat F hF q₁ r)))
      (projection (interval Γ)) := RelativeComparison.squareBody_finish _
theorem imageSquare_zero {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (imageSquare F hF H N r f G hG)
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    pathApp (homogeneousPathMap (DependentPathMapping.map
      (Functor.whiskerLeft (projection (interval Γ)).mapElements f) a d) (paste F hF H N r)) :=
  RelativeComparison.squareBody_zero _
theorem imageSquare_one {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (imageSquare F hF H N r f G hG)
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp (imagePaste F hF H N r f G hG) := RelativeComparison.squareBody_one _
end SquareKit.Cubical.Cartesian.NativeFourCellPasting
