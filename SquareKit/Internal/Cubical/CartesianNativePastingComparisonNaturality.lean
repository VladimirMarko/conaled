import SquareKit.Internal.Cubical.CartesianNativePastingPreservation
import SquareKit.Internal.Cubical.CartesianNativeHigherPathBodies

/-! Naturality of chosen mapped-composition comparisons under commuting family maps.
The vertical maps preserve primitive filling; the horizontal maps are arbitrary. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Cartesian.PathMapCoherence
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
theorem concat_square_postmap {a b c : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    {C : Family Γ} (g : B ⟶ C) (K : Filling C) (hK : K.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (box : OpenBox (reindex B σ) φ ρ),
      K.fill σ φ ρ (box.map (Functor.whiskerLeft σ.mapElements g)) =
        Term.map (Functor.whiskerLeft σ.mapElements g) (G.fill σ φ ρ box)) :
    RelativeComparison.squareBody (concat F hF K hK (f ≫ g) p q) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g)
      (RelativeComparison.squareBody (concat F hF G hG f p q)) :=
  (concatSquareRaw_postmap F hF G hG f p q g K hK hg).symm
theorem concat_square_premap {X : Family Γ} (e : X ⟶ A) (K : Filling X) (hK : K.Lawful)
    (he : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (box : OpenBox (reindex X σ) φ ρ),
      F.fill σ φ ρ (box.map (Functor.whiskerLeft σ.mapElements e)) =
        Term.map (Functor.whiskerLeft σ.mapElements e) (K.fill σ φ ρ box))
    {a b c : Term X} (p : Term (homogeneousPath X a b)) (q : Term (homogeneousPath X b c)) :
    RelativeComparison.squareBody (concat K hK G hG (e ≫ f) p q) =
      RelativeComparison.squareBody (concat F hF G hG f (homogeneousPathMap e p) (homogeneousPathMap e q)) :=
  concatSquareRaw_premap F hF G hG f e K hK he p q
end SquareKit.Cubical.Cartesian.PathMapCoherence

namespace SquareKit.Cubical.Cartesian.NativePastingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c d e : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (r : Term (homogeneousPath A c d)) (s : Term (homogeneousPath A d e))
attribute [local irreducible] homogeneousConcat NativeWhiskering.right three four PathMapCoherence.concat
theorem three_square_postmap {C : Family Γ} (g : B ⟶ C) (K : Filling C) (hK : K.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ) (ρ : Term (interval Ξ)) (box : OpenBox (reindex B σ) φ ρ),
      K.fill σ φ ρ (box.map (Functor.whiskerLeft σ.mapElements g)) =
        Term.map (Functor.whiskerLeft σ.mapElements g) (G.fill σ φ ρ box)) :
    RelativeComparison.squareBody (three (f ≫ g) F hF K hK p q r) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g)
      (RelativeComparison.squareBody (three f F hF G hG p q r)) := by
  unfold three
  apply NativePastingPreservation.square_concat_map_congr G hG g K hK hg
    (PathMapCoherence.concat F hF G hG (f) (homogeneousConcat F hF p q) r) (NativeWhiskering.right G hG (PathMapCoherence.concat F hF G hG (f) p q)
        (homogeneousPathMap f r))
    (PathMapCoherence.concat F hF K hK (f ≫ g) (homogeneousConcat F hF p q) r) (NativeWhiskering.right K hK (PathMapCoherence.concat F hF K hK (f ≫ g) p
        q) (homogeneousPathMap (f ≫ g) r))
  · exact (PathMapCoherence.concat_square_postmap f F hF G hG (homogeneousConcat F hF p q) r g K hK hg)
  · exact (NativePastingPreservation.right_square_congr K hK
      (PathMapCoherence.concat F hF K hK (f ≫ g) p q) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval
          Γ)).mapElements g) (Term.map f a) (Term.map f c)) (PathMapCoherence.concat F hF G hG f p q))
      (homogeneousPathMap (f ≫ g) r) (homogeneousPathMap g (homogeneousPathMap f r))
      (PathMapCoherence.concat_square_postmap f F hF G hG p q g K hK hg) rfl).trans
      (NativePastingPreservation.right_square_map G hG (homogeneousPathMap f r) g K hK hg (PathMapCoherence.concat F hF G hG f p q))
theorem four_square_postmap {C : Family Γ} (g : B ⟶ C) (K : Filling C) (hK : K.Lawful)
    (hg : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ) (ρ : Term (interval Ξ)) (box : OpenBox (reindex B σ) φ ρ),
      K.fill σ φ ρ (box.map (Functor.whiskerLeft σ.mapElements g)) =
        Term.map (Functor.whiskerLeft σ.mapElements g) (G.fill σ φ ρ box)) :
    RelativeComparison.squareBody (four (f ≫ g) F hF K hK p q r s) =
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements g)
      (RelativeComparison.squareBody (four f F hF G hG p q r s)) := by
  unfold four
  apply NativePastingPreservation.square_concat_map_congr G hG g K hK hg
    (PathMapCoherence.concat F hF G hG (f) (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s) (NativeWhiskering.right G hG (three f F hF G hG p q
        r) (homogeneousPathMap f s))
    (PathMapCoherence.concat F hF K hK (f ≫ g) (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s) (NativeWhiskering.right K hK (three (f ≫ g) F hF
        K hK p q r) (homogeneousPathMap (f ≫ g) s))
  · exact (PathMapCoherence.concat_square_postmap f F hF G hG (homogeneousConcat F hF (homogeneousConcat F hF p q) r) s g K hK hg)
  · exact (NativePastingPreservation.right_square_congr K hK
      (three (f ≫ g) F hF K hK p q r) (homogeneousPathMap (DependentPathMapping.map (Functor.whiskerLeft (projection (interval Γ)).mapElements g)
          (Term.map f a) (Term.map f d)) (three f F hF G hG p q r))
      (homogeneousPathMap (f ≫ g) s) (homogeneousPathMap g (homogeneousPathMap f s))
      (three_square_postmap f F hF G hG p q r g K hK hg) rfl).trans
      (NativePastingPreservation.right_square_map G hG (homogeneousPathMap f s) g K hK hg (three f F hF G hG p q r))
end SquareKit.Cubical.Cartesian.NativePastingComparison

namespace SquareKit.Cubical.Cartesian.NativePastingComparison
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B) (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
attribute [local irreducible] homogeneousConcat NativeWhiskering.right three four PathMapCoherence.concat
theorem three_square_premap {X : Family Γ} (e : X ⟶ A) (K : Filling X) (hK : K.Lawful)
    (he : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ) (ρ : Term (interval Ξ)) (box : OpenBox (reindex X σ) φ ρ),
      F.fill σ φ ρ (box.map (Functor.whiskerLeft σ.mapElements e)) =
        Term.map (Functor.whiskerLeft σ.mapElements e) (K.fill σ φ ρ box))
    {x y z w : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z))
    (R : Term (homogeneousPath X z w)) :
    RelativeComparison.squareBody (three (e ≫ f) K hK G hG P Q R) =
      RelativeComparison.squareBody (three f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q) (homogeneousPathMap e R)) := by
  have hc := (NativeSquare.concat_map e K F he hK hF P Q)
  unfold three
  apply NativePastingPreservation.square_concat_congr G hG
    (PathMapCoherence.concat K hK G hG (e ≫ f) (homogeneousConcat K hK P Q) R)
    (NativeWhiskering.right G hG (PathMapCoherence.concat K hK G hG (e ≫ f) P Q) (homogeneousPathMap (e ≫ f) R))
    (PathMapCoherence.concat F hF G hG (f) (homogeneousConcat F hF (homogeneousPathMap e P) (homogeneousPathMap e Q)) (homogeneousPathMap e R))
    (NativeWhiskering.right G hG (PathMapCoherence.concat F hF G hG (f) (homogeneousPathMap e P) (homogeneousPathMap e Q)) (homogeneousPathMap f
        (homogeneousPathMap e R)))
  · exact (PathMapCoherence.concat_square_premap f F hF G hG e K hK he (homogeneousConcat K hK P Q) R).trans (congrArg (fun t =>
      RelativeComparison.squareBody (PathMapCoherence.concat F hF G hG (f) t (homogeneousPathMap e R))) hc)
  · apply NativePastingPreservation.right_square_congr G hG
    · exact (PathMapCoherence.concat_square_premap f F hF G hG e K hK he P Q)
    · rfl
theorem four_square_premap {X : Family Γ} (e : X ⟶ A) (K : Filling X) (hK : K.Lawful)
    (he : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ) (ρ : Term (interval Ξ)) (box : OpenBox (reindex X σ) φ ρ),
      F.fill σ φ ρ (box.map (Functor.whiskerLeft σ.mapElements e)) =
        Term.map (Functor.whiskerLeft σ.mapElements e) (K.fill σ φ ρ box))
    {x y z w v : Term X} (P : Term (homogeneousPath X x y)) (Q : Term (homogeneousPath X y z))
    (R : Term (homogeneousPath X z w)) (S : Term (homogeneousPath X w v)) :
    RelativeComparison.squareBody (four (e ≫ f) K hK G hG P Q R S) =
      RelativeComparison.squareBody (four f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q) (homogeneousPathMap e R) (homogeneousPathMap e S)) := by
  have hc := (NativeSquare.concat_map e K F he hK hF P Q)
  have hc3 := (NativeSquare.concat_map e K F he hK hF (homogeneousConcat K hK P Q) R)
  have hc3' := hc3.trans (congrArg (fun t => homogeneousConcat F hF t (homogeneousPathMap e R)) hc)
  unfold four
  apply NativePastingPreservation.square_concat_congr G hG
    (PathMapCoherence.concat K hK G hG (e ≫ f) (homogeneousConcat K hK (homogeneousConcat K hK P Q) R) S)
    (NativeWhiskering.right G hG (three (e ≫ f) K hK G hG P Q R) (homogeneousPathMap (e ≫ f) S))
    (PathMapCoherence.concat F hF G hG (f) (homogeneousConcat F hF (homogeneousConcat F hF (homogeneousPathMap e P) (homogeneousPathMap e Q))
        (homogeneousPathMap e R)) (homogeneousPathMap e S))
    (NativeWhiskering.right G hG (three f F hF G hG (homogeneousPathMap e P) (homogeneousPathMap e Q) (homogeneousPathMap e R)) (homogeneousPathMap f
        (homogeneousPathMap e S)))
  · exact (PathMapCoherence.concat_square_premap f F hF G hG e K hK he (homogeneousConcat K hK (homogeneousConcat K hK P Q) R) S).trans (congrArg (fun t
      => RelativeComparison.squareBody (PathMapCoherence.concat F hF G hG (f) t (homogeneousPathMap e S))) hc3')
  · apply NativePastingPreservation.right_square_congr G hG
    · exact (three_square_premap f F hF G hG e K hK he P Q R)
    · rfl
end SquareKit.Cubical.Cartesian.NativePastingComparison

namespace SquareKit.Cubical.Cartesian.NativePastingComparison
open CategoryTheory
universe u
attribute [local irreducible] homogeneousConcat NativeWhiskering.right three four PathMapCoherence.concat
 theorem four_square_natural {Γ : Context.{u}} {X Y A B : Family Γ}
    (k : X ⟶ Y) (f : A ⟶ B) (e : X ⟶ A) (d : Y ⟶ B) (comm : k ≫ d = e ≫ f)
    (K : Filling X) (hK : K.Lawful) (L : Filling Y) (hL : L.Lawful)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (he : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ) (ρ : Term (interval Ξ)) (box : OpenBox (reindex X σ) φ ρ),
      F.fill σ φ ρ (box.map (Functor.whiskerLeft σ.mapElements e)) =
        Term.map (Functor.whiskerLeft σ.mapElements e) (K.fill σ φ ρ box))
    (hd : ∀ {Ξ : Context.{u}} (σ : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ) (ρ : Term (interval Ξ)) (box : OpenBox (reindex Y σ) φ ρ),
      G.fill σ φ ρ (box.map (Functor.whiskerLeft σ.mapElements d)) =
        Term.map (Functor.whiskerLeft σ.mapElements d) (L.fill σ φ ρ box))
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
end SquareKit.Cubical.Cartesian.NativePastingComparison

namespace SquareKit.Cubical.Cartesian.NativePastingComparison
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
end SquareKit.Cubical.Cartesian.NativePastingComparison
