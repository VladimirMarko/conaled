import Examples.RestrictedGroupNerveNaturality.Original.ChosenTriangle
import Examples.RestrictedGroupNerveNaturality.Original.EquivalencePaths
import Examples.RestrictedGroupNerveNaturality.Original.IdentityPrefix

section ChosenTriangleTransport
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.RecoveryChosenTriangleTransport
open CategoryTheory EquivalenceFamilies SeedActualPrefix
universe u
variable {Γ : Context.{u+1}} {A B C D : Family Γ}

theorem endpoint (f : A ⟶ B) (j : B ⟶ D) (i : A ⟶ C) (k : C ⟶ D)
    (square : f ≫ j = i ≫ k) (x : Term A) (x' : Term C) (hx : Term.map i x = x') :
    Term.map j (Term.map f x) = Term.map k x' :=
  (congrArg (fun m => Term.map m x) square).trans (congrArg (Term.map k) hx)

variable (f : A ⟶ B) (j : B ⟶ D) (i : A ⟶ C) (k : C ⟶ D)
  (square : f ≫ j = i ≫ k)
  {x y : Term A} (p : Term (homogeneousPath A x y))
  (q : Term (homogeneousPath B (Term.map f x) (Term.map f y)))
  (H : Term (homogeneousPath _ (homogeneousPathMap f p) q))
  {x' y' : Term C} (hx : Term.map i x = x') (hy : Term.map i y = y')

def transportedRight : Term (homogeneousPath D (Term.map k x') (Term.map k y')) :=
  retag (homogeneousPathMap j q) (endpoint f j i k square x x' hx)
    (endpoint f j i k square y y' hy)

noncomputable def triangle :
    Term (homogeneousPath _ (homogeneousPathMap k (retag (homogeneousPathMap i p) hx hy))
      (transportedRight f j i k square q hx hy)) := by
  let hp := endpoint f j i k square x x' hx
  let hq := endpoint f j i k square y y' hy
  let P := homogeneousPathMap j (homogeneousPathMap f p)
  let Q := homogeneousPathMap j q
  let H₀ := mapHigher j (homogeneousPathMap f p) q H
  let H₁ := retagHigherRight P Q (retag Q hp hq) hp hq (retag_heq Q hp hq).symm H₀
  have hmap : HEq (homogeneousPathMap k (retag (homogeneousPathMap i p) hx hy))
      (homogeneousPathMap k (homogeneousPathMap i p)) :=
    heq_of_pathApp_eq _ _ (SeedEquivalencePaths.map_relabel_body k (homogeneousPathMap i p) hx hy)
  have he : retag P hp hq = homogeneousPathMap k (retag (homogeneousPathMap i p) hx hy) :=
    eq_of_heq ((retag_heq P hp hq).trans ((mapSquare f j i k square p).trans hmap.symm))
  exact pathLam (pathApp H₁) ((pathApp_zero H₁).trans he) (pathApp_one H₁)

end SquareKit.Cubical.Presheaf.RecoveryChosenTriangleTransport
namespace SquareKit.Cubical.Presheaf.RecoveryChosenTriangleTransport
open CategoryTheory EquivalenceFamilies SeedActualPrefix RecoveryChosenTriangle
universe u
variable {Γ : Context.{u+1}} {A B C D : Family Γ}
  {f : A ⟶ B} (E : HomotopyEquivalence f)
  (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
  (g : B ⟶ A)
  (h : Term (homogeneousPath (reindex B (projection B))
    (Term.map (Functor.whiskerLeft (projection B).mapElements f)
      (Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B))) (generic B)))
  (x : Term A)
  (i : A ≅ C) (j : B ≅ D) {k : C ⟶ D} (E' : HomotopyEquivalence k)
  (square : f ≫ j.hom = i.hom ≫ k)
  (FC : Filling C) (hFC : FC.Lawful) (FD : Filling D) (hFD : FD.Lawful)
  (g' : D ⟶ C)
  (h' : Term (homogeneousPath (reindex D (projection D))
    (Term.map (Functor.whiskerLeft (projection D).mapElements k)
      (Term.map (Functor.whiskerLeft (projection D).mapElements g') (generic D))) (generic D)))
  (x' : Term C) (hx : Term.map i.hom x = x')
  (hy : Term.map i.hom (Term.map g (Term.map f x)) = Term.map g' (Term.map k x'))

noncomputable def transportedChosen := retag (homogeneousPathMap i.hom (chosenAt E FA hFA g h x)) hy hx

noncomputable def chosenComparison
    (K : Term (homogeneousPath _
      (transportedRight f j.hom i.hom k square (x := Term.map g (Term.map f x)) (y := x) (rightAt g h x) hy hx)
      (rightAt g' h' x'))) :
    Term (homogeneousPath _ (transportedChosen E FA hFA g h x i g' x' hx hy)
      (chosenAt E' FC hFC g' h' x')) := by
  let T := triangle f j.hom i.hom k square (chosenAt E FA hFA g h x) (rightAt g h x)
    (triangleAt E FA hFA FB hFB g h x) hy hx
  let F := pathFilling (FD.reindex (projection (interval Γ))) (hFD.reindex _)
    (Term.map k (Term.map g' (Term.map k x'))) (Term.map k x')
  let hF := pathFilling_lawful (FD.reindex (projection (interval Γ))) (hFD.reindex _)
    (Term.map k (Term.map g' (Term.map k x'))) (Term.map k x')
  exact RecoveryChosenTriangle.comparison E' FC hFC FD hFD g' h' x'
    (transportedChosen E FA hFA g h x i g' x' hx hy) (homogeneousConcat F hF T K)
end SquareKit.Cubical.Presheaf.RecoveryChosenTriangleTransport

namespace SquareKit.Cubical.Presheaf.RecoveryChosenTriangleTransport
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ}
  (σ : Δ ⟶ Γ) (f : A ⟶ B) {x y : Term A}
  (p : Term (homogeneousPath A x y))
  (q : Term (homogeneousPath B (Term.map f x) (Term.map f y)))
  (H : Term (homogeneousPath _ (homogeneousPathMap f p) q))

noncomputable def reindexTriangle :
    Term (homogeneousPath _
      (homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) (homogeneousReindex p σ))
      (homogeneousReindex q σ)) := by
  let J := homogeneousReindexIso B (Term.map f x) (Term.map f y) σ
  let R := homogeneousPathMap J.hom (homogeneousReindex H σ)
  have hleft : Term.map J.hom ((homogeneousPathMap f p).reindex σ) =
      homogeneousPathMap (Functor.whiskerLeft σ.mapElements f) (homogeneousReindex p σ) := by
    apply pathApp_injective
    rfl
  have hright : Term.map J.hom (q.reindex σ) = homogeneousReindex q σ := by
    apply pathApp_injective
    rfl
  exact pathLam (pathApp R) ((pathApp_zero R).trans hleft) ((pathApp_one R).trans hright)
end SquareKit.Cubical.Presheaf.RecoveryChosenTriangleTransport

end ChosenTriangleTransport
