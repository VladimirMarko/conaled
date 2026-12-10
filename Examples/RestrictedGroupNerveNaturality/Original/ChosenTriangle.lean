import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section ChosenTriangleComparison
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryChosenTriangle
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ} {f : A ⟶ B}
  (E : HomotopyEquivalence f) (FA : Filling A) (hFA : FA.Lawful)
  (FB : Filling B) (hFB : FB.Lawful) (g : B ⟶ A)
  (h : Term (homogeneousPath (reindex B (projection B))
    (Term.map (Functor.whiskerLeft (projection B).mapElements f)
      (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
  (x : Term A)
noncomputable def chosenAt := homogeneousReindex (E.chosenLeftInverse FA hFA g h) (pair (𝟙 Γ) x)
def rightAt := homogeneousReindex h (pair (𝟙 Γ) (Term.map f x))
noncomputable def triangleAt :
    Term (homogeneousPath (homogeneousPath B (Term.map f (Term.map g (Term.map f x))) (Term.map f x))
      (homogeneousPathMap f (chosenAt E FA hFA g h x)) (rightAt g h x)) := by
  let τ := pair (𝟙 Γ) x
  let π := projection A
  let f' := Functor.whiskerLeft π.mapElements f
  let g' := Functor.whiskerLeft π.mapElements g
  let y := Term.map f' (generic A)
  let J := homogeneousReindexIso (reindex B π) (Term.map f' (Term.map g' y)) y τ
  exact homogeneousPathMap J.hom (homogeneousReindex (OriginalChosenLeftTriangle.triangle E FA hFA FB hFB g h) τ)
noncomputable def comparison (p : Term (homogeneousPath A (Term.map g (Term.map f x)) x))
    (H : Term (homogeneousPath (homogeneousPath B (Term.map f (Term.map g (Term.map f x))) (Term.map f x))
      (homogeneousPathMap f p) (rightAt g h x))) :
    Term (homogeneousPath (homogeneousPath A (Term.map g (Term.map f x)) x)
      p (chosenAt E FA hFA g h x)) := by
  let y := Term.map g (Term.map f x)
  let F := pathFilling (FA.reindex (projection (interval Γ))) (hFA.reindex _) y x
  let hF := pathFilling_lawful (FA.reindex (projection (interval Γ))) (hFA.reindex _) y x
  let G := pathFilling (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f y) (Term.map f x)
  let hG := pathFilling_lawful (FB.reindex (projection (interval Γ))) (hFB.reindex _) (Term.map f y) (Term.map f x)
  let Q := homogeneousConcat G hG H (homogeneousReverse (triangleAt E FA hFA FB hFB g h x))
  apply StructureIdentity.Coherence.reflectPath (HomotopyLevels.pathMap f y x)
    (HomotopyLevels.pathMapEquivalence f E FA hFA FB hFB y x) F hF p (chosenAt E FA hFA g h x)
  exact Term.map (OriginalSquareRectification.endpointIso
    (SeedChoices.pathMap_eq f p).symm (SeedChoices.pathMap_eq f (chosenAt E FA hFA g h x)).symm).hom Q
end SquareKit.Cubical.Presheaf.RecoveryChosenTriangle

end ChosenTriangleComparison
