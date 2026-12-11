import SquareKit.Internal.Cubical.NativePastingPreservation
import SquareKit.Internal.Cubical.NativeHigherPathBodies

/-! Naturality of chosen mapped-composition comparisons under commuting family maps.
The vertical maps preserve primitive filling; the horizontal maps are arbitrary. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Presheaf.NativeConcat
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
theorem mappedSquareComparison_postmap {C : Family Γ} (g : B ⟶ C) (K : Filling C) (hK : K.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex B s) φ),
      K.fill s φ (box.map (Functor.whiskerLeft s.mapElements g)) =
        Term.map (Functor.whiskerLeft s.mapElements g) (G.fill s φ box)) :
    pathApp (mappedSquareComparison (f ≫ g) F hF K hK p q) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements
      (mapLine (a := Term.map f a) g (homogeneousPathMap f q)))
      (pathApp (mappedSquareComparison f F hF G hG p q)) := by
  let δ := mapLine (a := Term.map f a) g (homogeneousPathMap f q)
  let L := filling (a := Term.map f a) (homogeneousPathMap f q) G hG
  let M := filling (a := Term.map (f ≫ g) a) (homogeneousPathMap (f ≫ g) q) K hK
  have hL : L.Lawful := pathFilling_lawful _ (hG.reindex _) _ _
  have hM : M.Lawful := pathFilling_lawful _ (hK.reindex _) _ _
  apply RelativeFillingComparison.comparison_body_map_congr δ L hL M hM
    (mapLine_filling g G hG K hK hg (homogeneousPathMap f q))
  · apply Term.ext
    intro x
    rfl
  · have hb := (pathApp_one (mappedSquareComparison (f ≫ g) F hF K hK p q)).symm.trans
      (mappedSquareComparison_one (f ≫ g) F hF K hK p q)
    have ht := (pathApp_one (mappedSquareComparison f F hF G hG p q)).symm.trans
      (mappedSquareComparison_one f F hF G hG p q)
    have hm := squarePath_map g G hG K hK hg (homogeneousPathMap f p) (homogeneousPathMap f q)
    exact hb.trans (hm.trans (congrArg (Term.map δ) ht).symm)
theorem mappedSquareComparison_premap {X : Family Γ} (e : X ⟶ A) (K : Filling X) (hK : K.Lawful)
    (he : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex X s) φ),
      F.fill s φ (box.map (Functor.whiskerLeft s.mapElements e)) =
        Term.map (Functor.whiskerLeft s.mapElements e) (K.fill s φ box))
    {x y z : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z)) :
    pathApp (mappedSquareComparison (e ≫ f) K hK G hG P Q) =
    pathApp (mappedSquareComparison f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q)) := by
  let L := filling (a := Term.map (e ≫ f) x) (homogeneousPathMap (e ≫ f) Q) G hG
  have hL : L.Lawful := pathFilling_lawful _ (hG.reindex _) _ _
  apply RelativeFillingComparison.comparison_body_map_congr (𝟙 _) L hL L hL (fun _ _ _ => rfl)
  · have h := squarePath_map e K hK F hF he P Q
    exact (congrArg (Term.map (mapLine (a := Term.map e x) f (homogeneousPathMap e Q))) h).symm
  · have hb := (pathApp_one (mappedSquareComparison (e ≫ f) K hK G hG P Q)).symm.trans
      (mappedSquareComparison_one (e ≫ f) K hK G hG P Q)
    have ht := (pathApp_one (mappedSquareComparison f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q))).symm.trans
      (mappedSquareComparison_one f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q))
    exact hb.trans ht.symm
end SquareKit.Cubical.Presheaf.NativeConcat

namespace SquareKit.Cubical.Presheaf.NativeConcat
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
theorem comparisonCube_postmap {C : Family Γ} (g : B ⟶ C) (K : Filling C) (hK : K.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex B s) φ),
      K.fill s φ (box.map (Functor.whiskerLeft s.mapElements g)) =
        Term.map (Functor.whiskerLeft s.mapElements g) (G.fill s φ box)) :
    comparisonCube (f ≫ g) F hF K hK p q =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval (total (interval Γ))))) ≫
      projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g)
      (comparisonCube f F hF G hG p q) := by
  have h := mappedSquareComparison_postmap f F hF G hG p q g K hK hg
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso
    (reindex C (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Term.reindex (Term.map (f ≫ g) a) (projection (interval Γ))) (pathApp (homogeneousPathMap (f ≫ g) q))
    (projection (interval (total (interval Γ))))).hom t)) h
theorem mappedConcat_square_postmap {C : Family Γ} (g : B ⟶ C) (K : Filling C) (hK : K.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex B s) φ),
      K.fill s φ (box.map (Functor.whiskerLeft s.mapElements g)) =
        Term.map (Functor.whiskerLeft s.mapElements g) (G.fill s φ box)) :
    RelativeComparison.squareBody (mappedConcat (f ≫ g) F hF K hK p q) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g)
      (RelativeComparison.squareBody (mappedConcat f F hF G hG p q)) := by
  have h := congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (comparisonCube_postmap f F hF G hG p q g K hK hg)
  exact (comparisonCube_top (f ≫ g) F hF K hK p q).symm.trans (h.trans
    (congrArg (Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g))
      (comparisonCube_top f F hF G hG p q)))
theorem comparisonCube_premap {X : Family Γ} (e : X ⟶ A) (K : Filling X) (hK : K.Lawful)
    (he : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex X s) φ),
      F.fill s φ (box.map (Functor.whiskerLeft s.mapElements e)) =
        Term.map (Functor.whiskerLeft s.mapElements e) (K.fill s φ box))
    {x y z : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z)) :
    comparisonCube (e ≫ f) K hK G hG P Q =
    comparisonCube f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q) := by
  have h := mappedSquareComparison_premap f F hF G hG e K hK he P Q
  exact congrArg (fun t => pathApp (Term.map (pathReindexIso
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Term.reindex (Term.map (e ≫ f) x) (projection (interval Γ))) (pathApp (homogeneousPathMap (e ≫ f) Q))
    (projection (interval (total (interval Γ))))).hom t)) h
theorem mappedConcat_square_premap {X : Family Γ} (e : X ⟶ A) (K : Filling X) (hK : K.Lawful)
    (he : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex X s) φ),
      F.fill s φ (box.map (Functor.whiskerLeft s.mapElements e)) =
        Term.map (Functor.whiskerLeft s.mapElements e) (K.fill s φ box))
    {x y z : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z)) :
    RelativeComparison.squareBody (mappedConcat (e ≫ f) K hK G hG P Q) =
    RelativeComparison.squareBody (mappedConcat f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q)) := by
  have h := congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (comparisonCube_premap f F hF G hG e K hK he P Q)
  exact (comparisonCube_top (e ≫ f) K hK G hG P Q).symm.trans
    (h.trans (comparisonCube_top f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q)))
end SquareKit.Cubical.Presheaf.NativeConcat

namespace SquareKit.Cubical.Presheaf.NativePastingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c d e : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (r : Term (homogeneousPath A c d)) (s : Term (homogeneousPath A d e))
attribute [local irreducible] homogeneousConcat NativeWhiskering.right NativeConcat.mappedConcat three four
theorem three_square_postmap {C : Family Γ} (g : B ⟶ C) (K : Filling C) (hK : K.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex B σ) φ),
      K.fill σ φ (box.map (Functor.whiskerLeft σ.mapElements g)) =
        Term.map (Functor.whiskerLeft σ.mapElements g) (G.fill σ φ box)) :
    RelativeComparison.squareBody (three (f ≫ g) F hF K hK p q r) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g)
      (RelativeComparison.squareBody (three f F hF G hG p q r)) := by
  unfold three
  apply NativePastingPreservation.square_concat_map_congr G hG g K hK hg
    (NativeConcat.mappedConcat (f) F hF G hG (homogeneousConcat F hF p q) r) (NativeWhiskering.right G hG (NativeConcat.mappedConcat (f) F hF G hG p q)
        (homogeneousPathMap f r))
    (NativeConcat.mappedConcat (f ≫ g) F hF K hK (homogeneousConcat F hF p q) r) (NativeWhiskering.right K hK (NativeConcat.mappedConcat (f ≫ g) F hF K hK
        p q) (homogeneousPathMap (f ≫ g) r))
  · exact (NativeConcat.mappedConcat_square_postmap f F hF G hG (homogeneousConcat F hF p q) r g K hK hg)
  · exact (NativePastingPreservation.right_square_congr K hK
      (NativeConcat.mappedConcat (f ≫ g) F hF K hK p q) (homogeneousPathMap (NativeFourCellPasting.pathMap g (Term.map f a) (Term.map f c))
          (NativeConcat.mappedConcat f F hF G hG p q))
      (homogeneousPathMap (f ≫ g) r) (homogeneousPathMap g (homogeneousPathMap f r))
      (NativeConcat.mappedConcat_square_postmap f F hF G hG p q g K hK hg) rfl).trans
      (NativePastingPreservation.right_square_map G hG (homogeneousPathMap f r) g K hK hg (NativeConcat.mappedConcat f F hF G hG p q))
theorem four_square_postmap {C : Family Γ} (g : B ⟶ C) (K : Filling C) (hK : K.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex B σ) φ),
      K.fill σ φ (box.map (Functor.whiskerLeft σ.mapElements g)) =
        Term.map (Functor.whiskerLeft σ.mapElements g) (G.fill σ φ box)) :
    RelativeComparison.squareBody (four (f ≫ g) F hF K hK p q r s) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g)
      (RelativeComparison.squareBody (four f F hF G hG p q r s)) := by
  unfold four
  apply NativePastingPreservation.square_concat_map_congr G hG g K hK hg
    (NativeConcat.mappedConcat (f) F hF G hG (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s) (NativeWhiskering.right G hG (three f F hF G hG p
        q r) (homogeneousPathMap f s))
    (NativeConcat.mappedConcat (f ≫ g) F hF K hK (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s) (NativeWhiskering.right K hK (three (f ≫ g) F
        hF K hK p q r) (homogeneousPathMap (f ≫ g) s))
  · exact (NativeConcat.mappedConcat_square_postmap f F hF G hG (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s g K hK hg)
  · exact (NativePastingPreservation.right_square_congr K hK
      (three (f ≫ g) F hF K hK p q r) (homogeneousPathMap (NativeFourCellPasting.pathMap g (Term.map f a) (Term.map f d)) (three f F hF G hG p q r))
      (homogeneousPathMap (f ≫ g) s) (homogeneousPathMap g (homogeneousPathMap f s))
      (three_square_postmap f F hF G hG p q r g K hK hg) rfl).trans
      (NativePastingPreservation.right_square_map G hG (homogeneousPathMap f s) g K hK hg (three f F hF G hG p q r))
end SquareKit.Cubical.Presheaf.NativePastingComparison

namespace SquareKit.Cubical.Presheaf.NativePastingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
attribute [local irreducible] homogeneousConcat NativeWhiskering.right three four NativeConcat.mappedConcat
theorem three_square_premap {X : Family Γ} (e : X ⟶ A) (K : Filling X) (hK : K.Lawful)
    (he : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex X σ) φ),
      F.fill σ φ (box.map (Functor.whiskerLeft σ.mapElements e)) =
        Term.map (Functor.whiskerLeft σ.mapElements e) (K.fill σ φ box))
    {x y z w : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z))
    (R : Term (homogeneousPath X z w)) :
    RelativeComparison.squareBody (three (e ≫ f) K hK G hG P Q R) =
      RelativeComparison.squareBody (three f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q) (homogeneousPathMap e R)) := by
  have hc := (NativeConcat.concat_map e K hK F hF he P Q).symm
  unfold three
  apply NativePastingPreservation.square_concat_congr G hG
    (NativeConcat.mappedConcat (e ≫ f) K hK G hG (homogeneousConcat K hK P Q) R)
    (NativeWhiskering.right G hG (NativeConcat.mappedConcat (e ≫ f) K hK G hG P Q) (homogeneousPathMap (e ≫ f) R))
    (NativeConcat.mappedConcat (f) F hF G hG (homogeneousConcat F hF (homogeneousPathMap e P) (homogeneousPathMap e Q)) (homogeneousPathMap e R))
    (NativeWhiskering.right G hG (NativeConcat.mappedConcat (f) F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q)) (homogeneousPathMap f
        (homogeneousPathMap e R)))
  · exact (NativeConcat.mappedConcat_square_premap f F hF G hG e K hK he (homogeneousConcat K hK P Q) R).trans (congrArg (fun t =>
      RelativeComparison.squareBody (NativeConcat.mappedConcat (f) F hF G hG t (homogeneousPathMap e R))) hc)
  · apply NativePastingPreservation.right_square_congr G hG
    · exact (NativeConcat.mappedConcat_square_premap f F hF G hG e K hK he P Q)
    · rfl
theorem four_square_premap {X : Family Γ} (e : X ⟶ A) (K : Filling X) (hK : K.Lawful)
    (he : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex X σ) φ),
      F.fill σ φ (box.map (Functor.whiskerLeft σ.mapElements e)) =
        Term.map (Functor.whiskerLeft σ.mapElements e) (K.fill σ φ box))
    {x y z w v : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z))
    (R : Term (homogeneousPath X z w)) (S : Term (homogeneousPath X w v)) :
    RelativeComparison.squareBody (four (e ≫ f) K hK G hG P Q R S) =
      RelativeComparison.squareBody (four f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q) (homogeneousPathMap e R) (homogeneousPathMap e S)) := by
  have hc := (NativeConcat.concat_map e K hK F hF he P Q).symm
  have hc3 := (NativeConcat.concat_map e K hK F hF he (homogeneousConcat K hK P Q) R).symm
  have hc3' := hc3.trans (congrArg (fun t => homogeneousConcat F hF t (homogeneousPathMap e R)) hc)
  unfold four
  apply NativePastingPreservation.square_concat_congr G hG
    (NativeConcat.mappedConcat (e ≫ f) K hK G hG (homogeneousConcat K hK (homogeneousConcat K hK P Q) R) S)
    (NativeWhiskering.right G hG (three (e ≫ f) K hK G hG P Q R) (homogeneousPathMap (e ≫ f) S))
    (NativeConcat.mappedConcat (f) F hF G hG (homogeneousConcat F hF (homogeneousConcat F hF (homogeneousPathMap e P) (homogeneousPathMap e Q))
        (homogeneousPathMap e R)) (homogeneousPathMap e S))
    (NativeWhiskering.right G hG (three f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q) (homogeneousPathMap e R)) (homogeneousPathMap f
        (homogeneousPathMap e S)))
  · exact (NativeConcat.mappedConcat_square_premap f F hF G hG e K hK he (homogeneousConcat K hK (homogeneousConcat K hK P Q) R) S).trans (congrArg (fun t
      => RelativeComparison.squareBody (NativeConcat.mappedConcat (f) F hF G hG t (homogeneousPathMap e S))) hc3')
  · apply NativePastingPreservation.right_square_congr G hG
    · exact (three_square_premap f F hF G hG e K hK he P Q R)
    · rfl
end SquareKit.Cubical.Presheaf.NativePastingComparison

namespace SquareKit.Cubical.Presheaf.NativePastingComparison
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat NativeWhiskering.right three four
 theorem four_square_natural {Γ : Context.{u}} {X Y A B : Family Γ}
    (k : X ⟶ Y) (f : A ⟶ B) (e : X ⟶ A) (d : Y ⟶ B) (comm : k ≫ d = e ≫ f)
    (K : Filling X) (hK : K.Lawful) (L : Filling Y) (hL : L.Lawful)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (he : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex X σ) φ),
      F.fill σ φ (box.map (Functor.whiskerLeft σ.mapElements e)) =
        Term.map (Functor.whiskerLeft σ.mapElements e) (K.fill σ φ box))
    (hd : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Cofibration Ξ) (box : OpenBox (reindex Y σ) φ),
      G.fill σ φ (box.map (Functor.whiskerLeft σ.mapElements d)) =
        Term.map (Functor.whiskerLeft σ.mapElements d) (L.fill σ φ box))
    {x y z w v : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z))
    (R : Term (homogeneousPath X z w)) (S : Term (homogeneousPath X w v)) :
    RelativeComparison.squareBody (four f F hF G hG
      (homogeneousPathMap e P) (homogeneousPathMap e Q) (homogeneousPathMap e R) (homogeneousPathMap e S)) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements d)
      (RelativeComparison.squareBody (four k K hK L hL P Q R S)) := by
  have hp := four_square_postmap k K hK L hL P Q R S d G hG hd
  have hq := four_square_premap f F hF G hG e K hK he P Q R S
  have hc := congrArg (fun t => RelativeComparison.squareBody (four t K hK G hG P Q R S)) comm
  exact hq.symm.trans (hc.symm.trans hp)
end SquareKit.Cubical.Presheaf.NativePastingComparison

namespace SquareKit.Cubical.Presheaf.NativePastingComparison
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat four
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
theorem four_square_congr {a b c d e a' b' c' d' e' : Term A}
    (P : Term (homogeneousPath A a b)) (Q : Term (homogeneousPath A b c))
    (R : Term (homogeneousPath A c d)) (S : Term (homogeneousPath A d e))
    (P' : Term (homogeneousPath A a' b')) (Q' : Term (homogeneousPath A b' c'))
    (R' : Term (homogeneousPath A c' d')) (S' : Term (homogeneousPath A d' e'))
    (hP : pathApp P = pathApp P') (hQ : pathApp Q = pathApp Q')
    (hR : pathApp R = pathApp R') (hS : pathApp S = pathApp S') :
    RelativeComparison.squareBody (four f F hF G hG P Q R S) =
      RelativeComparison.squareBody (four f F hF G hG P' Q' R' S') := by
  have ha : a = a' := (pathApp_zero P).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ false)) hP).trans (pathApp_zero P'))
  have hb : b = b' := (pathApp_one P).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ true)) hP).trans (pathApp_one P'))
  have hc : c = c' := (pathApp_one Q).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ true)) hQ).trans (pathApp_one Q'))
  have hd : d = d' := (pathApp_one R).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ true)) hR).trans (pathApp_one R'))
  have he : e = e' := (pathApp_one S).symm.trans
    ((congrArg (fun t => Term.reindex t (endpointSub Γ true)) hS).trans (pathApp_one S'))
  cases ha
  cases hb
  cases hc
  cases hd
  cases he
  cases pathApp_injective hP
  cases pathApp_injective hQ
  cases pathApp_injective hR
  cases pathApp_injective hS
  rfl
end SquareKit.Cubical.Presheaf.NativePastingComparison
