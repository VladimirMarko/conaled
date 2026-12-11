import SquareKit.Internal.Cubical.NativePathAssociativity
import SquareKit.Internal.Cubical.NativePathWhiskering
/-! Four-cell selected pasting and comparison with the paste of its actual mapped images. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.NativeFourCellPasting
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
  let K : Filling (homogeneousPath A a d) := pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  have hK := pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  let C₁ := NativeWhiskering.right F hF H (homogeneousConcat F hF q₀ r)
  let C₂ := NativeAssociativity.associator F hF a p₁ q₀ r
  let C₃ := NativeWhiskering.right F hF (NativeWhiskering.left F hF p₁ N) r
  let C₄ := homogeneousReverse (NativeAssociativity.associator F hF a p₁ q₁ r)
  exact homogeneousConcat K hK (homogeneousConcat K hK (homogeneousConcat K hK C₁ C₂) C₃) C₄
noncomputable def square := RelativeComparison.squareBody (paste F hF H N r)
theorem square_left : (square F hF H N r).reindex (endpointSub (total (interval Γ)) false) =
    a.reindex (projection (interval Γ)) := RelativeComparison.squareBody_start _
theorem square_right : (square F hF H N r).reindex (endpointSub (total (interval Γ)) true) =
    d.reindex (projection (interval Γ)) := RelativeComparison.squareBody_finish _
theorem square_zero : (square F hF H N r).reindex
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    pathApp (homogeneousConcat F hF p₀ (homogeneousConcat F hF q₀ r)) :=
  RelativeComparison.squareBody_zero _
theorem square_one : (square F hF H N r).reindex
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp (homogeneousConcat F hF p₁ (homogeneousConcat F hF q₁ r)) :=
  RelativeComparison.squareBody_one _
end SquareKit.Cubical.Presheaf.NativeFourCellPasting
namespace SquareKit.Cubical.Presheaf.NativePastingComparison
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
    (NativeConcat.mappedConcat f F hF G hG (homogeneousConcat F hF p q) r)
    (NativeWhiskering.right G hG (NativeConcat.mappedConcat f F hF G hG p q) (homogeneousPathMap f r))
noncomputable def four : Term (homogeneousPath (homogeneousPath B (Term.map f a) (Term.map f e))
    (homogeneousPathMap f (homogeneousConcat F hF (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s))
    (homogeneousConcat G hG (homogeneousConcat G hG (homogeneousConcat G hG (homogeneousPathMap f p)
      (homogeneousPathMap f q)) (homogeneousPathMap f r)) (homogeneousPathMap f s))) :=
  homogeneousConcat
    (pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f e))
    (pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f e))
    (NativeConcat.mappedConcat f F hF G hG (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s)
    (NativeWhiskering.right G hG (three f F hF G hG p q r) (homogeneousPathMap f s))
end SquareKit.Cubical.Presheaf.NativePastingComparison

namespace SquareKit.Cubical.Presheaf.NativeFourCellPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c d : Term A}
    {p₀ p₁ : Term (homogeneousPath A a b)} {q₀ q₁ : Term (homogeneousPath A b c)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath A b c) q₀ q₁))
    (r : Term (homogeneousPath A c d))
noncomputable def sourcePrefix := NativeWhiskering.right F hF H (homogeneousConcat F hF q₀ r)
noncomputable def sourceAssociator := NativeAssociativity.associator F hF a p₁ q₀ r
noncomputable def naturalitySuffix := NativeWhiskering.right F hF (NativeWhiskering.left F hF p₁ N) r
noncomputable def targetInverseAssociator := homogeneousReverse (NativeAssociativity.associator F hF a p₁ q₁ r)
def pathMap {B : Family Γ} (f : A ⟶ B) (a d : Term A) :
    homogeneousPath A a d ⟶ homogeneousPath B (Term.map f a) (Term.map f d) :=
  SelectedPathTransport.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f) a d
theorem pathMap_apply {B : Family Γ} (f : A ⟶ B) (a d : Term A)
    (p : Term (homogeneousPath A a d)) : Term.map (pathMap f a d) p = homogeneousPathMap f p := by
  apply pathApp_injective
  rfl
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativeWhiskering.left NativeAssociativity.associator homogeneousReverse
noncomputable def imagePaste {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :=
  let L : Filling (homogeneousPath B (Term.map f a) (Term.map f d)) := pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d)
  let hL : L.Lawful := pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d)
  let k := pathMap f a d
  let C₁ := sourcePrefix F hF (q₀ := q₀) H r
  let C₂ := sourceAssociator F hF (p₁ := p₁) (q₀ := q₀) r
  let C₃ := naturalitySuffix F hF (p₁ := p₁) N r
  let C₄ := targetInverseAssociator F hF (p₁ := p₁) (q₁ := q₁) r
  homogeneousConcat L hL
    (homogeneousConcat L hL
      (homogeneousConcat L hL (homogeneousPathMap k C₁) (homogeneousPathMap k C₂))
      (homogeneousPathMap k C₃)) (homogeneousPathMap k C₄)

noncomputable def imageComparison {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :=
  let K : Filling (homogeneousPath A a d) := pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  let hK : K.Lawful := pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a d
  let L : Filling (homogeneousPath B (Term.map f a) (Term.map f d)) := pathFilling (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d)
  let hL : L.Lawful := pathFilling_lawful (G.reindex (projection (interval Γ))) (hG.reindex _) (Term.map f a) (Term.map f d)
  let k := pathMap f a d
  let C₁ := sourcePrefix F hF (q₀ := q₀) H r
  let C₂ := sourceAssociator F hF (p₁ := p₁) (q₀ := q₀) r
  let C₃ := naturalitySuffix F hF (p₁ := p₁) N r
  let C₄ := targetInverseAssociator F hF (p₁ := p₁) (q₁ := q₁) r
  NativePastingComparison.four (A := homogeneousPath A a d)
    (B := homogeneousPath B (Term.map f a) (Term.map f d))
    (a := homogeneousConcat F hF p₀ (homogeneousConcat F hF q₀ r))
    (b := homogeneousConcat F hF p₁ (homogeneousConcat F hF q₀ r))
    (c := homogeneousConcat F hF (homogeneousConcat F hF p₁ q₀) r)
    (d := homogeneousConcat F hF (homogeneousConcat F hF p₁ q₁) r)
    (e := homogeneousConcat F hF p₁ (homogeneousConcat F hF q₁ r))
    k K hK L hL C₁ C₂ C₃ C₄

theorem imageComparison_source {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (pathApp (imageComparison F hF H N r f G hG)) (endpointSub Γ false) =
    homogeneousPathMap (SelectedPathTransport.map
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
      (projection (interval Γ)) :=
  (RelativeComparison.squareBody_start (imageComparison F hF H N r f G hG)).trans
    (congrArg (fun t => t.reindex (projection (interval Γ)))
      (pathMap_apply f a d (homogeneousConcat F hF p₀ (homogeneousConcat F hF q₀ r))))
theorem imageSquare_right {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (imageSquare F hF H N r f G hG) (endpointSub (total (interval Γ)) true) =
    Term.reindex (homogeneousPathMap f (homogeneousConcat F hF p₁ (homogeneousConcat F hF q₁ r)))
      (projection (interval Γ)) :=
  (RelativeComparison.squareBody_finish (imageComparison F hF H N r f G hG)).trans
    (congrArg (fun t => t.reindex (projection (interval Γ)))
      (pathMap_apply f a d (homogeneousConcat F hF p₁ (homogeneousConcat F hF q₁ r))))
theorem imageSquare_zero {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (imageSquare F hF H N r f G hG)
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    pathApp (homogeneousPathMap (SelectedPathTransport.map
      (Functor.whiskerLeft (projection (interval Γ)).mapElements f) a d) (paste F hF H N r)) :=
  RelativeComparison.squareBody_zero _
theorem imageSquare_one {B : Family Γ} (f : A ⟶ B) (G : Filling B) (hG : G.Lawful) :
    Term.reindex (imageSquare F hF H N r f G hG)
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp (imagePaste F hF H N r f G hG) := RelativeComparison.squareBody_one _
end SquareKit.Cubical.Presheaf.NativeFourCellPasting
