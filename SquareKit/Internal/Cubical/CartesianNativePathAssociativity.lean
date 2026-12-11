import SquareKit.Internal.Cubical.CartesianDependentPathMapping
import SquareKit.Internal.Cubical.CartesianTwoPathBody
import SquareKit.Internal.Cubical.CartesianDependentPasting
import SquareKit.Internal.Cubical.CartesianPathMapCoherence
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))

private theorem concat_body_congr {x y z x' y' z' : Term A}
    (s : Term (homogeneousPath A x y)) (t : Term (homogeneousPath A y z))
    (s' : Term (homogeneousPath A x' y')) (t' : Term (homogeneousPath A y' z'))
    (hs : pathApp s = pathApp s') (ht : pathApp t = pathApp t') :
    pathApp (homogeneousConcat F hF s t) = pathApp (homogeneousConcat F hF s' t') := by
  have hx : x = x' := (pathApp_zero s).symm.trans
    ((congrArg (fun w => Term.reindex w (endpointSub Γ false)) hs).trans (pathApp_zero s'))
  have hy : y = y' := (pathApp_one s).symm.trans
    ((congrArg (fun w => Term.reindex w (endpointSub Γ true)) hs).trans (pathApp_one s'))
  have hz : z = z' := (pathApp_one t).symm.trans
    ((congrArg (fun w => Term.reindex w (endpointSub Γ true)) ht).trans (pathApp_one t'))
  cases hx
  cases hy
  cases hz
  cases pathApp_injective hs
  cases pathApp_injective ht
  rfl

noncomputable def rightLine := SquareOutputComparison.line
  (Term.reindex b (projection (interval Γ))) (pathApp r) (DependentPasting.square F q r)
  (NativeSquare.fill_left F hF false _ _ _ _ _) (NativeSquare.fill_right F hF false _ _ _ _ _)
noncomputable def expandedLine := homogeneousConcat (F.reindex (projection (interval Γ))) (hF.reindex _)
  (homogeneousReindex p (projection (interval Γ))) (rightLine F hF q r)
noncomputable def expandedSquare := Term.reindex (pathApp (expandedLine F hF p q r)) (swapIntervals Γ)

theorem expanded_left :
    Term.reindex (expandedSquare F hF p q r) (intervalSub (endpointSub Γ false)) =
      Term.reindex a (projection (interval Γ)) := pathApp_zero (expandedLine F hF p q r)
theorem expanded_right :
    Term.reindex (expandedSquare F hF p q r) (intervalSub (endpointSub Γ true)) = pathApp r :=
  pathApp_one (expandedLine F hF p q r)

private theorem expanded_face (β : Bool) {v : Term A} (t : Term (homogeneousPath A b v))
    (ht : pathApp (homogeneousReindex (rightLine F hF q r) (endpointSub Γ β)) = pathApp t) :
    Term.reindex (expandedSquare F hF p q r) (endpointSub (total (interval Γ)) β) =
      pathApp (homogeneousConcat F hF p t) := by
  have hn := congrArg pathApp (homogeneousConcat_reindex
    (F.reindex (projection (interval Γ))) (hF.reindex _)
    (homogeneousReindex p (projection (interval Γ))) (rightLine F hF q r) (endpointSub Γ β))
  have hc := concat_body_congr F hF
    (homogeneousReindex (homogeneousReindex p (projection (interval Γ))) (endpointSub Γ β))
    (homogeneousReindex (rightLine F hF q r) (endpointSub Γ β)) p t rfl ht
  exact (pathApp_reindex (expandedLine F hF p q r) (endpointSub Γ β)).symm.trans (hn.trans hc)

theorem expanded_zero :
    Term.reindex (expandedSquare F hF p q r) (endpointSub (total (interval Γ)) false) =
      pathApp (homogeneousConcat F hF p q) := by
  apply expanded_face F hF p q r false q
  exact (congrArg pathApp (SquareOutputComparison.line_output
    (Term.reindex b (projection (interval Γ))) (pathApp r) (DependentPasting.square F q r)
    (NativeSquare.fill_left F hF false _ _ _ _ _) (NativeSquare.fill_right F hF false _ _ _ _ _) false)).trans
    (NativeSquare.fill_source F hF false _ _ _ _ _)

theorem expanded_one :
    Term.reindex (expandedSquare F hF p q r) (endpointSub (total (interval Γ)) true) =
      pathApp (homogeneousConcat F hF p (homogeneousConcat F hF q r)) := by
  apply expanded_face F hF p q r true (homogeneousConcat F hF q r)
  exact congrArg pathApp (SquareOutputComparison.line_output
    (Term.reindex b (projection (interval Γ))) (pathApp r) (DependentPasting.square F q r)
    (NativeSquare.fill_left F hF false _ _ _ _ _) (NativeSquare.fill_right F hF false _ _ _ _ _) true)

/-- Associate the actual selected composites without sethood or interval connections. -/
noncomputable def associator : Term (homogeneousPath (homogeneousPath A a d)
    (homogeneousConcat F hF p (homogeneousConcat F hF q r))
    (homogeneousConcat F hF (homogeneousConcat F hF p q) r)) := by
  let V := DependentPasting.square F (homogeneousConcat F hF p q) r
  have vl : Term.reindex V (intervalSub (endpointSub Γ false)) =
      Term.reindex a (projection (interval Γ)) := NativeSquare.fill_left F hF false _ _ _ _ _
  have vr : Term.reindex V (intervalSub (endpointSub Γ true)) = pathApp r :=
    NativeSquare.fill_right F hF false _ _ _ _ _
  have vs : Term.reindex V (endpointSub (total (interval Γ)) false) =
      pathApp (homogeneousConcat F hF p q) := NativeSquare.fill_source F hF false _ _ _ _ _
  let C := SquareOutputComparison.outputs (Term.reindex a (projection (interval Γ))) (pathApp r)
    (expandedSquare F hF p q r) (expanded_left F hF p q r) (expanded_right F hF p q r)
    V vl vr false ((expanded_zero F hF p q r).trans vs.symm) F hF
  let e := PathMapCoherence.endpointIso (a := a) rfl (pathApp_one r)
  let H := homogeneousPathMap e.hom C
  have h₀ : Term.map e.hom (SquareOutputComparison.output
      (Term.reindex a (projection (interval Γ))) (pathApp r) (expandedSquare F hF p q r)
      (expanded_left F hF p q r) (expanded_right F hF p q r) true) =
      homogeneousConcat F hF p (homogeneousConcat F hF q r) := by
    apply pathApp_injective
    exact expanded_one F hF p q r
  have h₁ : Term.map e.hom (SquareOutputComparison.output
      (Term.reindex a (projection (interval Γ))) (pathApp r) V vl vr true) =
      homogeneousConcat F hF (homogeneousConcat F hF p q) r := by
    apply pathApp_injective
    rfl
  exact pathLam (pathApp H) ((pathApp_zero H).trans h₀) ((pathApp_one H).trans h₁)

noncomputable def square :=
  Term.reindex (RelativeComparison.squareBody (associator F hF p q r)) (swapIntervals Γ)
theorem square_left :
    Term.reindex (square F hF p q r) (intervalSub (endpointSub Γ false)) =
      Term.reindex a (projection (interval Γ)) :=
  RelativeComparison.squareBody_start (associator F hF p q r)
theorem square_right :
    Term.reindex (square F hF p q r) (intervalSub (endpointSub Γ true)) =
      Term.reindex d (projection (interval Γ)) :=
  RelativeComparison.squareBody_finish (associator F hF p q r)
theorem square_zero :
    Term.reindex (square F hF p q r) (endpointSub (total (interval Γ)) false) =
      pathApp (homogeneousConcat F hF p (homogeneousConcat F hF q r)) :=
  RelativeComparison.squareBody_zero (associator F hF p q r)
theorem square_one :
    Term.reindex (square F hF p q r) (endpointSub (total (interval Γ)) true) =
      pathApp (homogeneousConcat F hF (homogeneousConcat F hF p q) r) :=
  RelativeComparison.squareBody_one (associator F hF p q r)

end SquareKit.Cubical.Cartesian.NativeAssociativity

namespace SquareKit.Cubical.Cartesian.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (hf : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ Γ) (φ : Subcontext Ξ)
      (ρ : Term (interval Ξ)) (c : OpenBox (reindex A s) φ ρ),
      G.fill s φ ρ (c.map (Functor.whiskerLeft s.mapElements f)) =
        Term.map (Functor.whiskerLeft s.mapElements f) (F.fill s φ ρ c))
    {a b c d : Term A} (p : Term (homogeneousPath A a b))
    (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))

include hf in
theorem rightLine_map :
    homogeneousPathMap (Functor.whiskerLeft (projection (interval Γ)).mapElements f)
      (rightLine F hF q r) = rightLine G hG (homogeneousPathMap f q) (homogeneousPathMap f r) := by
  apply pathApp_injective
  exact congrArg (fun t => Term.reindex t (swapIntervals Γ))
    (NativeSquare.fill_map f false (Term.reindex b (projection (interval Γ)))
      (pathApp r) (pathApp q) (pathApp_zero q) ((pathApp_one q).trans (pathApp_zero r).symm)
      F G hf).symm

include hf in
theorem expandedSquare_map :
    Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f)
      (expandedSquare F hF p q r) =
    expandedSquare G hG (homogeneousPathMap f p) (homogeneousPathMap f q) (homogeneousPathMap f r) := by
  have h := NativeSquare.concat_map (Functor.whiskerLeft (projection (interval Γ)).mapElements f)
    (F.reindex (projection (interval Γ))) (G.reindex (projection (interval Γ)))
    (fun s φ ρ c => hf (s ≫ projection (interval Γ)) φ ρ c)
    (hF.reindex _) (hG.reindex _) (homogeneousReindex p (projection (interval Γ))) (rightLine F hF q r)
  have h' := congrArg (fun t => homogeneousConcat (G.reindex (projection (interval Γ))) (hG.reindex _)
    (homogeneousReindex (homogeneousPathMap f p) (projection (interval Γ))) t)
    (rightLine_map f F hF G hG hf q r)
  exact congrArg (fun t => Term.reindex (pathApp t) (swapIntervals Γ)) (h.trans h')

theorem square_outputs : square F hF p q r =
    Term.reindex (RelativeComparison.squareBody (SquareOutputComparison.outputs
      (Term.reindex a (projection (interval Γ))) (pathApp r)
      (expandedSquare F hF p q r) (expanded_left F hF p q r) (expanded_right F hF p q r)
      (DependentPasting.square F (homogeneousConcat F hF p q) r)
      (NativeSquare.fill_left F hF false _ _ _ _ _) (NativeSquare.fill_right F hF false _ _ _ _ _)
      false ((expanded_zero F hF p q r).trans (NativeSquare.fill_source F hF false _ _ _ _ _).symm)
      F hF)) (swapIntervals Γ) := rfl

include hf in
theorem square_map :
    Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f)
      (square F hF p q r) =
    square G hG (homogeneousPathMap f p) (homogeneousPathMap f q) (homogeneousPathMap f r) := by
  have hU := expandedSquare_map f F hF G hG hf p q r
  have hV : Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f)
      (DependentPasting.square F (homogeneousConcat F hF p q) r) =
      DependentPasting.square G
        (homogeneousConcat G hG (homogeneousPathMap f p) (homogeneousPathMap f q))
        (homogeneousPathMap f r) := by
    have h := (NativeSquare.fill_map f false (Term.reindex a (projection (interval Γ)))
      (pathApp r) (pathApp (homogeneousConcat F hF p q))
      (pathApp_zero (homogeneousConcat F hF p q))
      ((pathApp_one (homogeneousConcat F hF p q)).trans (pathApp_zero r).symm) F G hf).symm
    exact h.trans (congrArg (fun t => DependentPasting.square G t (homogeneousPathMap f r))
      (NativeSquare.concat_map f F G hf hF hG p q))
  have hm := SquareOutputComparison.outputs_square_map f
    (Term.reindex a (projection (interval Γ))) (pathApp r)
    (expandedSquare F hF p q r) (expanded_left F hF p q r) (expanded_right F hF p q r)
    (DependentPasting.square F (homogeneousConcat F hF p q) r)
    (NativeSquare.fill_left F hF false _ _ _ _ _) (NativeSquare.fill_right F hF false _ _ _ _ _)
    false ((expanded_zero F hF p q r).trans (NativeSquare.fill_source F hF false _ _ _ _ _).symm)
    F hF G hG hf
  have hc := SquareOutputComparison.outputs_square_congr
    (Term.reindex (Term.map f a) (projection (interval Γ))) (pathApp (homogeneousPathMap f r))
    (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f) (expandedSquare F hF p q r))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
      (expanded_left F hF p q r))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
      (expanded_right F hF p q r))
    (Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements f)
      (DependentPasting.square F (homogeneousConcat F hF p q) r))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
      (NativeSquare.fill_left F hF false _ _ _ _ _))
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
      (NativeSquare.fill_right F hF false _ _ _ _ _)) false
    (congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements f))
      ((expanded_zero F hF p q r).trans (NativeSquare.fill_source F hF false _ _ _ _ _).symm))
    G hG _ _ hU hV
    (expanded_left G hG (homogeneousPathMap f p) (homogeneousPathMap f q) (homogeneousPathMap f r))
    (expanded_right G hG (homogeneousPathMap f p) (homogeneousPathMap f q) (homogeneousPathMap f r))
    (NativeSquare.fill_left G hG false _ _ _ _ _) (NativeSquare.fill_right G hG false _ _ _ _ _)
    ((expanded_zero G hG (homogeneousPathMap f p) (homogeneousPathMap f q) (homogeneousPathMap f r)).trans
      (NativeSquare.fill_source G hG false _ _ _ _ _).symm)
  exact congrArg (fun t => Term.reindex t (swapIntervals Γ)) (hm.symm.trans hc)

end SquareKit.Cubical.Cartesian.NativeAssociativity
