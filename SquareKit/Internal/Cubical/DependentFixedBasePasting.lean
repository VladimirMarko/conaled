import SquareKit.Internal.Cubical.DependentMappedPasting
import SquareKit.Internal.Cubical.NativeHigherPathBodies

/-! Naturality of dependent composition under a fiber map over one fixed base path.
The source and target fillings remain independent. All four faces and total-path
assembly are retained, with reflexive first projection. -/

set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.DependentMappedPasting.FixedBase
open CategoryTheory DependentPasting NativeTransportComposition
universe u
attribute [local irreducible] homogeneousConcat
variable {Γ : Context.{u}} {A : Family Γ} (E D : Family (total A)) (m : E ⟶ D)
    (F : Filling A) (hF : F.Lawful) (G : Filling E) (hG : G.Lawful)
    (H : Filling D) (hH : H.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber E a)) (y : Term (fiber E b)) (z : Term (fiber E c))
    (P : Term (line E p)) (Q : Term (line E q))
    (P₀ : Term.reindex P (endpointSub Γ false) = Term.convert (line_zero E p).symm x)
    (P₁ : Term.convert (line_one E p) (Term.reindex P (endpointSub Γ true)) = y)
    (Q₀ : Term.reindex Q (endpointSub Γ false) = Term.convert (line_zero E q).symm y)
    (Q₁ : Term.convert (line_one E q) (Term.reindex Q (endpointSub Γ true)) = z)

def fiberMap (v : Term A) : fiber E v ⟶ fiber D v :=
  Functor.whiskerLeft (pair (𝟙 Γ) v).mapElements m

def sectionMap {v w : Term A} (s : Term (homogeneousPath A v w)) : line E s ⟶ line D s :=
  Functor.whiskerLeft (lineMap s).mapElements m

private theorem map_convert {Ξ Ω : Context.{u}} {B C : Family Ω} (e : B ⟶ C)
    (s t : Ξ ⟶ Ω) (hst : s = t)
    (hB : reindex B s = reindex B t) (hC : reindex C s = reindex C t)
    (v : Term (reindex B s)) :
    Term.map (Functor.whiskerLeft t.mapElements e) (Term.convert hB v) =
      Term.convert hC (Term.map (Functor.whiskerLeft s.mapElements e) v) := by
  cases hst
  rfl

include P₀ in
theorem mapped_zero : Term.reindex (Term.map (sectionMap E D m p) P) (endpointSub Γ false) =
    Term.convert (line_zero D p).symm (Term.map (fiberMap E D m a) x) := by
  have h := congrArg (Term.map (Functor.whiskerLeft
    (endpointSub Γ false ≫ lineMap p).mapElements m)) P₀
  have hm := map_convert m (pair (𝟙 Γ) a) (endpointSub Γ false ≫ lineMap p)
    (congrArg (pair (𝟙 Γ)) (pathApp_zero p).symm)
    (line_zero E p).symm (line_zero D p).symm x
  exact h.trans hm

include P₁ in
theorem mapped_one : Term.convert (line_one D p)
    (Term.reindex (Term.map (sectionMap E D m p) P) (endpointSub Γ true)) =
    Term.map (fiberMap E D m b) y := by
  have hm := map_convert m (endpointSub Γ true ≫ lineMap p) (pair (𝟙 Γ) b)
    (congrArg (pair (𝟙 Γ)) (pathApp_one p))
    (line_one E p) (line_one D p) (Term.reindex P (endpointSub Γ true))
  exact hm.symm.trans (congrArg (Term.map (fiberMap E D m b)) P₁)

noncomputable def before := Term.map (sectionMap E D m (homogeneousConcat F hF p q))
  (composite F hF E G hG p q x y P Q P₀ P₁ Q₀)
noncomputable def after := composite F hF D H hH p q
  (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m b) y)
  (Term.map (sectionMap E D m p) P) (Term.map (sectionMap E D m q) Q)
  (mapped_zero E D m p x P P₀)
  (mapped_one E D m p y P P₁)
  (mapped_zero E D m q y Q Q₀)

noncomputable def squareMap := Functor.whiskerLeft (NativeTransportComposition.squareMap F hF p q).mapElements m

theorem left_map : Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements
    (squareMap E D m F hF p q)) (concatLeft F hF E p q x) =
    concatLeft F hF D p q (Term.map (fiberMap E D m a) x) := by
  refine map_convert m
    (pair (projection (interval Γ)) (Term.reindex a (projection (interval Γ))))
    (endpointSub (total (interval Γ)) false ≫ NativeTransportComposition.squareMap F hF p q) ?_
    (squareFamily_left F hF E p q).symm (squareFamily_left F hF D p q).symm
    (Term.reindex x (projection (interval Γ)))
  exact congrArg (pair (projection (interval Γ)))
    (NativeConcat.square_left F hF p q).symm

theorem right_map : Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements
    (squareMap E D m F hF p q)) (right F hF E p q Q) =
    right F hF D p q (Term.map (sectionMap E D m q) Q) := by
  refine map_convert m (pair (projection (interval Γ)) (pathApp q))
    (endpointSub (total (interval Γ)) true ≫ NativeTransportComposition.squareMap F hF p q) ?_
    (squareFamily_right F hF E p q).symm (squareFamily_right F hF D p q).symm Q
  exact congrArg (pair (projection (interval Γ)))
    (NativeConcat.square_right F hF p q).symm

theorem bottom_map : Term.map (Functor.whiskerLeft (liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements
    (squareMap E D m F hF p q)) (bottom F hF E p q P) =
    bottom F hF D p q (Term.map (sectionMap E D m p) P) := by
  refine map_convert m (pair (projection (interval Γ)) (pathApp p))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false) ≫ NativeTransportComposition.squareMap F hF p q) ?_
    (squareFamily_zero F hF E p q).symm (squareFamily_zero F hF D p q).symm P
  exact congrArg (pair (projection (interval Γ)))
    (NativeConcat.square_zero F hF p q).symm


private theorem initial_map {Ξ : Context.{u}}
    {B C : Family (total (interval (total (interval Ξ))))} (f : B ⟶ C)
    (l : Term (reindex B (endpointSub (total (interval Ξ)) false)))
    (r : Term (reindex B (endpointSub (total (interval Ξ)) true)))
    (v : Term (reindex B (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false))))
    (h₀ : v.reindex (endpointSub Ξ false) = l.reindex (endpointSub Ξ false))
    (h₁ : v.reindex (endpointSub Ξ true) = r.reindex (endpointSub Ξ false)) :
    Term.map (Functor.whiskerLeft (endpointSub Ξ false).mapElements (SelectedPathTransport.map f l r))
      (Term.map (pathReindexIso B l r (endpointSub Ξ false)).inv (pathLam v h₀ h₁)) =
    Term.map (pathReindexIso C
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Ξ)) false).mapElements f) l)
      (Term.map (Functor.whiskerLeft (endpointSub (total (interval Ξ)) true).mapElements f) r)
      (endpointSub Ξ false)).inv
      (pathLam (Term.map (Functor.whiskerLeft
        (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)).mapElements f) v)
        (congrArg (Term.map (Functor.whiskerLeft
          (endpointSub Ξ false ≫ liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)).mapElements f)) h₀)
        (congrArg (Term.map (Functor.whiskerLeft
          (endpointSub Ξ true ≫ liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)).mapElements f)) h₁)) := by
  apply Term.map_injective_of_iso (pathReindexIso C _ _ (endpointSub Ξ false))
  apply pathApp_injective
  exact (congrArg pathApp (SelectedPathTransport.reindex_inverse_map f l r (endpointSub Ξ false)
    (pathLam v h₀ h₁))).trans
    (congrArg pathApp (Term.map_iso_roundtrip (pathReindexIso C _ _ (endpointSub Ξ false)).symm _)).symm

noncomputable def rawTop := DependentPathMapping.topComparison (squareMap E D m F hF p q)
  (G.reindex (NativeTransportComposition.squareMap F hF p q))
  (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hG.reindex _) (hH.reindex _)
  (concatLeft F hF E p q x) (right F hF E p q Q) (initial F hF E p q x y P Q P₀ P₁ Q₀)

noncomputable abbrev topFamily := reindex (squareFamily F hF D p q)
  (liftSub (interval (total (interval Γ))) (endpointSub Γ true))
noncomputable def topLeft := Term.reindex (Term.map
  (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements (squareMap E D m F hF p q))
  (concatLeft F hF E p q x)) (endpointSub Γ true)
noncomputable def topRight := Term.reindex (Term.map
  (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements (squareMap E D m F hF p q))
  (right F hF E p q Q)) (endpointSub Γ true)

noncomputable def rawBody := pathApp (Term.map
  (pathReindexIso (topFamily D F hF p q) (topLeft E D m F hF p q x)
    (topRight E D m F hF p q Q) (projection (interval Γ))).hom
  (pathApp (rawTop E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)))

noncomputable def cellBody : Term (reindex (line D (homogeneousConcat F hF p q))
    (projection (interval (total (interval Γ))))) :=
  Term.convert (congrArg (fun C => reindex C (projection (interval (total (interval Γ)))))
    (squareFamily_one F hF D p q))
    (Term.reindex (rawBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (swapIntervals Γ))

theorem rawBody_zero : Term.reindex
    (rawBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    Term.map (Functor.whiskerLeft
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)).mapElements
      (squareMap E D m F hF p q))
      (pathApp (squareTop (G.reindex (NativeTransportComposition.squareMap F hF p q)) (hG.reindex _)
        (concatLeft F hF E p q x) (right F hF E p q Q) (initial F hF E p q x y P Q P₀ P₁ Q₀))) := by
  apply Term.ext
  intro v
  let w := (projection (interval Γ)).mapElements.obj v
  exact congrArg (fun t : Term (path (topFamily D F hF p q)
      (topLeft E D m F hF p q x) (topRight E D m F hF p q Q)) =>
        (t.val w).val.val (𝟙 w) v.val.2)
    (pathApp_zero (rawTop E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))

private theorem converted_square_zero {Ξ : Context.{u}} {B C : Family (total (interval Ξ))}
    (h : B = C) (t : Term (reindex B (liftSub (interval Ξ) (projection (interval Ξ)))))
    (v : Term B)
    (ht : Term.reindex t (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)) = v) :
    Term.reindex (Term.convert (congrArg (fun K => reindex K
      (projection (interval (total (interval Ξ))))) h) (Term.reindex t (swapIntervals Ξ)))
      (endpointSub (total (interval Ξ)) false) = Term.convert h v := by
  cases h
  exact ht

theorem cellBody_zero : Term.reindex
    (cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) false) = before E D m F hF G hG p q x y P Q P₀ P₁ Q₀ := by
  have h := converted_square_zero (squareFamily_one F hF D p q)
    (rawBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) _
    (rawBody_zero E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
  have hm := map_convert m
    ((liftSub (interval (total (interval Γ))) (endpointSub Γ true)) ≫
      NativeTransportComposition.squareMap F hF p q)
    (pair (projection (interval Γ)) (pathApp (homogeneousConcat F hF p q)))
    (congrArg (pair (projection (interval Γ))) (NativeConcat.square_one F hF p q))
    (squareFamily_one F hF E p q) (squareFamily_one F hF D p q)
    (pathApp (squareTop (G.reindex (NativeTransportComposition.squareMap F hF p q)) (hG.reindex _)
      (concatLeft F hF E p q x) (right F hF E p q Q) (initial F hF E p q x y P Q P₀ P₁ Q₀)))
  exact h.trans hm.symm

noncomputable def targetTop := squareTop
  (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hH.reindex _)
  (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements
    (squareMap E D m F hF p q)) (concatLeft F hF E p q x))
  (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements
    (squareMap E D m F hF p q)) (right F hF E p q Q))
  (Term.map (Functor.whiskerLeft (endpointSub Γ false).mapElements
    (SelectedPathTransport.map (squareMap E D m F hF p q)
      (concatLeft F hF E p q x) (right F hF E p q Q)))
    (initial F hF E p q x y P Q P₀ P₁ Q₀))

theorem rawBody_one_mapped : Term.reindex
    (rawBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp (targetTop E D m F hF H hH p q x y P Q P₀ P₁ Q₀) := by
  apply Term.ext
  intro v
  let w := (projection (interval Γ)).mapElements.obj v
  exact congrArg (fun t : Term (path (topFamily D F hF p q)
      (topLeft E D m F hF p q x) (topRight E D m F hF p q Q)) =>
        (t.val w).val.val (𝟙 w) v.val.2)
    (pathApp_one (rawTop E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))

noncomputable def targetMappedTop := squareTopOfSection
  (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hH.reindex _)
  (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements
    (squareMap E D m F hF p q)) (concatLeft F hF E p q x))
  (Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements
    (squareMap E D m F hF p q)) (right F hF E p q Q))
  (Term.map (Functor.whiskerLeft
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements
    (squareMap E D m F hF p q)) (bottom F hF E p q P))
  (congrArg (Term.map (Functor.whiskerLeft
    (endpointSub Γ false ≫ liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements
    (squareMap E D m F hF p q))) (bottom_zero F hF E p q x P P₀))
  (congrArg (Term.map (Functor.whiskerLeft
    (endpointSub Γ true ≫ liftSub (interval (total (interval Γ))) (endpointSub Γ false)).mapElements
    (squareMap E D m F hF p q))) (bottom_one F hF E p q y P Q P₁ Q₀))

theorem targetTop_mapped : pathApp (targetTop E D m F hF H hH p q x y P Q P₀ P₁ Q₀) =
    pathApp (targetMappedTop E D m F hF H hH p q x y P Q P₀ P₁ Q₀) := by
  let f := squareMap E D m F hF p q
  let l := concatLeft F hF E p q x
  let r := right F hF E p q Q
  let l' := Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements f) l
  let r' := Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) true).mapElements f) r
  exact congrArg (fun t => pathApp (squareTop
    (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hH.reindex _) l' r' t))
    (initial_map f l r (bottom F hF E p q P) (bottom_zero F hF E p q x P P₀)
      (bottom_one F hF E p q y P Q P₁ Q₀))

theorem targetMappedTop_body : pathApp (targetMappedTop E D m F hF H hH p q x y P Q P₀ P₁ Q₀) =
    pathApp (squareTop (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hH.reindex _)
      (concatLeft F hF D p q (Term.map (fiberMap E D m a) x))
      (right F hF D p q (Term.map (sectionMap E D m q) Q))
      (initial F hF D p q (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m b) y)
        (Term.map (sectionMap E D m p) P) (Term.map (sectionMap E D m q) Q)
        (mapped_zero E D m p x P P₀)
        (mapped_one E D m p y P P₁)
        (mapped_zero E D m q y Q Q₀))) := by
  apply eq_of_heq
  exact squareTopOfSection_body_heq
    (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hH.reindex _)
    _ _ _ _ _ (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hH.reindex _)
    _ _ _ _ _ rfl HEq.rfl
    (heq_of_eq (left_map E D m F hF p q x))
    (heq_of_eq (right_map E D m F hF p q Q))
    (heq_of_eq (bottom_map E D m F hF p q P))

theorem targetTop_body : pathApp (targetTop E D m F hF H hH p q x y P Q P₀ P₁ Q₀) =
    pathApp (squareTop (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hH.reindex _)
      (concatLeft F hF D p q (Term.map (fiberMap E D m a) x))
      (right F hF D p q (Term.map (sectionMap E D m q) Q))
      (initial F hF D p q (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m b) y)
        (Term.map (sectionMap E D m p) P) (Term.map (sectionMap E D m q) Q)
        (mapped_zero E D m p x P P₀)
        (mapped_one E D m p y P P₁)
        (mapped_zero E D m q y Q Q₀))) :=
  (targetTop_mapped E D m F hF H hH p q x y P Q P₀ P₁ Q₀).trans
    (targetMappedTop_body E D m F hF H hH p q x y P Q P₀ P₁ Q₀)

theorem rawBody_one : Term.reindex
    (rawBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    pathApp (squareTop (H.reindex (NativeTransportComposition.squareMap F hF p q)) (hH.reindex _)
      (concatLeft F hF D p q (Term.map (fiberMap E D m a) x))
      (right F hF D p q (Term.map (sectionMap E D m q) Q))
      (initial F hF D p q (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m b) y)
        (Term.map (sectionMap E D m p) P) (Term.map (sectionMap E D m q) Q)
        (mapped_zero E D m p x P P₀)
        (mapped_one E D m p y P P₁)
        (mapped_zero E D m q y Q Q₀))) :=
  (rawBody_one_mapped E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀).trans
    (targetTop_body E D m F hF H hH p q x y P Q P₀ P₁ Q₀)

private theorem converted_square_one {Ξ : Context.{u}} {B C : Family (total (interval Ξ))}
    (h : B = C) (t : Term (reindex B (liftSub (interval Ξ) (projection (interval Ξ)))))
    (v : Term B)
    (ht : Term.reindex t (liftSub (interval (total (interval Ξ))) (endpointSub Ξ true)) = v) :
    Term.reindex (Term.convert (congrArg (fun K => reindex K
      (projection (interval (total (interval Ξ))))) h) (Term.reindex t (swapIntervals Ξ)))
      (endpointSub (total (interval Ξ)) true) = Term.convert h v := by
  cases h
  exact ht

theorem cellBody_one : Term.reindex
    (cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) true) = after E D m F hF H hH p q x y P Q P₀ P₁ Q₀ :=
  converted_square_one (squareFamily_one F hF D p q) _ _
    (rawBody_one E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)

noncomputable def cell : Term (homogeneousPath (line D (homogeneousConcat F hF p q))
    (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
    (after E D m F hF H hH p q x y P Q P₀ P₁ Q₀)) :=
  pathLam (cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (cellBody_zero E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (cellBody_one E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)

theorem rawBody_start : Term.reindex
    (rawBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) false) =
    Term.reindex (topLeft E D m F hF p q x) (projection (interval Γ)) :=
  pathApp_zero (Term.map (pathReindexIso (topFamily D F hF p q)
    (topLeft E D m F hF p q x) (topRight E D m F hF p q Q) (projection (interval Γ))).hom
    (pathApp (rawTop E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)))

theorem rawBody_finish : Term.reindex
    (rawBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) true) =
    Term.reindex (topRight E D m F hF p q Q) (projection (interval Γ)) :=
  pathApp_one (Term.map (pathReindexIso (topFamily D F hF p q)
    (topLeft E D m F hF p q x) (topRight E D m F hF p q Q) (projection (interval Γ))).hom
    (pathApp (rawTop E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)))

private theorem converted_square_endpoint {Ξ : Context.{u}} {B C : Family (total (interval Ξ))}
    (h : B = C) (t : Term (reindex B (liftSub (interval Ξ) (projection (interval Ξ)))))
    (ε : Bool) (v : Term (reindex B (endpointSub Ξ ε)))
    (ht : Term.reindex t (endpointSub (total (interval Ξ)) ε) = Term.reindex v (projection (interval Ξ))) :
    let T := Term.convert (congrArg (fun K => reindex K
      (projection (interval (total (interval Ξ))))) h) (Term.reindex t (swapIntervals Ξ))
    Term.reindex T (liftSub (interval (total (interval Ξ))) (endpointSub Ξ ε)) =
      Term.reindex (Term.reindex (Term.reindex T (endpointSub (total (interval Ξ)) false))
        (endpointSub Ξ ε)) (projection (interval Ξ)) := by
  cases h
  exact ht.trans (congrArg (fun z => Term.reindex (Term.reindex z (endpointSub Ξ false))
    (projection (interval Ξ))) ht).symm

private theorem dependent_square_endpoint {Ξ : Context.{u}} {B C : Family (total (interval Ξ))}
    (h : B = C) {l : Term (reindex B (endpointSub Ξ false))}
    {r : Term (reindex B (endpointSub Ξ true))} {p q : Term (path B l r)}
    (R : Term (homogeneousPath (path B l r) p q)) (ε : Bool) :
    let t := pathApp (Term.map (pathReindexIso B l r (projection (interval Ξ))).hom (pathApp R))
    let T := Term.convert (congrArg (fun K => reindex K
      (projection (interval (total (interval Ξ))))) h) (Term.reindex t (swapIntervals Ξ))
    Term.reindex T (liftSub (interval (total (interval Ξ))) (endpointSub Ξ ε)) =
      Term.reindex (Term.reindex (Term.reindex T (endpointSub (total (interval Ξ)) false))
        (endpointSub Ξ ε)) (projection (interval Ξ)) := by
  cases ε
  · exact converted_square_endpoint h _ false l (pathApp_zero _)
  · exact converted_square_endpoint h _ true r (pathApp_one _)

theorem cellBody_endpoint (ε : Bool) : Term.reindex
    (cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) =
    Term.reindex (Term.reindex (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
      (endpointSub Γ ε)) (projection (interval Γ)) := by
  have h := dependent_square_endpoint (squareFamily_one F hF D p q)
    (rawTop E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) ε
  exact h.trans (congrArg (fun t => Term.reindex (Term.reindex t (endpointSub Γ ε))
    (projection (interval Γ))) (cellBody_zero E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))

theorem cell_body : pathApp (cell E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) =
    cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ :=
  pathApp_lam _ _ _

theorem cell_endpoint (ε : Bool) : Term.reindex
    (pathApp (cell E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) =
    Term.reindex (Term.reindex (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
      (endpointSub Γ ε)) (projection (interval Γ)) := by
  rw [cell_body]
  exact cellBody_endpoint E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ ε

include hG in
theorem before_zero : Term.reindex (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
    (endpointSub Γ false) = Term.convert (line_zero D (homogeneousConcat F hF p q)).symm
      (Term.map (fiberMap E D m a) x) :=
  mapped_zero E D m (homogeneousConcat F hF p q) x _
    (composite_zero F hF E G hG p q x y P Q P₀ P₁ Q₀)

include hG Q₁ in
theorem before_one : Term.convert (line_one D (homogeneousConcat F hF p q))
    (Term.reindex (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀) (endpointSub Γ true)) =
    Term.map (fiberMap E D m c) z :=
  mapped_one E D m (homogeneousConcat F hF p q) z _
    (composite_one F hF E G hG p q x y z P Q P₀ P₁ Q₀ Q₁)

noncomputable def totalSquare : Term (sigma (reindex A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (reindex D (liftSub A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))) :=
  sigmaIntro (Term.reindex (pathApp (homogeneousConcat F hF p q))
    (projection (interval (total (interval Γ)))))
    (cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)

theorem total_first : sigmaFst (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) =
    Term.reindex (pathApp (homogeneousConcat F hF p q))
      (projection (interval (total (interval Γ)))) :=
  sigmaFst_intro _ _

theorem total_second : sigmaSnd (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) =
    cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ :=
  sigmaSnd_intro _ _

theorem total_zero : Term.reindex (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) false) =
    totalBody D (homogeneousConcat F hF p q) (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀) :=
  (sigmaIntro_reindex
    (B := reindex D (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (Term.reindex (pathApp (homogeneousConcat F hF p q)) (projection (interval (total (interval Γ)))))
    (cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) false)).trans
  (congrArg (sigmaIntro (B := reindex D (liftSub A (projection (interval Γ))))
    (pathApp (homogeneousConcat F hF p q)))
    (cellBody_zero E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))

theorem total_one : Term.reindex (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) true) =
    totalBody D (homogeneousConcat F hF p q) (after E D m F hF H hH p q x y P Q P₀ P₁ Q₀) :=
  (sigmaIntro_reindex
    (B := reindex D (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (Term.reindex (pathApp (homogeneousConcat F hF p q)) (projection (interval (total (interval Γ)))))
    (cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) true)).trans
  (congrArg (sigmaIntro (B := reindex D (liftSub A (projection (interval Γ))))
    (pathApp (homogeneousConcat F hF p q)))
    (cellBody_one E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))

private theorem assembled_endpoint {Ξ : Context.{u}} {B : Family Ξ}
    (C : Family (total B)) {v w : Term B} (r : Term (homogeneousPath B v w))
    (t : Term (line C r))
    (T : Term (reindex (line C r) (projection (interval (total (interval Ξ))))))
    (ε : Bool)
    (h : Term.reindex T (liftSub (interval (total (interval Ξ))) (endpointSub Ξ ε)) =
      Term.reindex (Term.reindex t (endpointSub Ξ ε)) (projection (interval Ξ))) :
    Term.reindex (sigmaIntro
      (B := reindex C (liftSub B (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ))))
      (Term.reindex (pathApp r) (projection (interval (total (interval Ξ))))) T)
      (liftSub (interval (total (interval Ξ))) (endpointSub Ξ ε)) =
      Term.reindex (Term.reindex (totalBody C r t) (endpointSub Ξ ε)) (projection (interval Ξ)) := by
  apply Term.ext
  intro z
  apply Sigma.ext
  · rfl
  exact heq_of_eq (congrArg (fun t => t.val z) h)

theorem total_endpoint (ε : Bool) : Term.reindex
    (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) =
    Term.reindex (Term.reindex (totalBody D (homogeneousConcat F hF p q)
      (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)) (endpointSub Γ ε))
      (projection (interval Γ)) :=
  assembled_endpoint D (homogeneousConcat F hF p q)
    (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
    (cellBody E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) ε
    (cellBody_endpoint E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ ε)

theorem total_left : Term.reindex
    (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    Term.reindex (sigmaIntro a (Term.map (fiberMap E D m a) x)) (projection (interval Γ)) :=
  (total_endpoint E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ false).trans
    (congrArg (fun t => Term.reindex t (projection (interval Γ)))
      (totalBody_zero D (homogeneousConcat F hF p q) _ _
        (before_zero E D m F hF G hG p q x y P Q P₀ P₁ Q₀)))

include Q₁ in
theorem total_right : Term.reindex
    (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    Term.reindex (sigmaIntro c (Term.map (fiberMap E D m c) z)) (projection (interval Γ)) :=
  (total_endpoint E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ true).trans
    (congrArg (fun t => Term.reindex t (projection (interval Γ)))
      (totalBody_one D (homogeneousConcat F hF p q) _ _
        (before_one E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁)))

include hH in
theorem after_zero : Term.reindex (after E D m F hF H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub Γ false) = Term.convert (line_zero D (homogeneousConcat F hF p q)).symm
      (Term.map (fiberMap E D m a) x) :=
  composite_zero F hF D H hH p q _ _ _ _ _ _ _

include hH Q₁ in
theorem after_one : Term.convert (line_one D (homogeneousConcat F hF p q))
    (Term.reindex (after E D m F hF H hH p q x y P Q P₀ P₁ Q₀) (endpointSub Γ true)) =
    Term.map (fiberMap E D m c) z :=
  composite_one F hF D H hH p q _ _ _ _ _ _ _ _
    (mapped_one E D m q z Q Q₁)

noncomputable def beforePath := totalPath D (homogeneousConcat F hF p q)
  (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m c) z)
  (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
  (before_zero E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
  (before_one E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁)
noncomputable def afterPath := totalPath D (homogeneousConcat F hF p q)
  (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m c) z)
  (after E D m F hF H hH p q x y P Q P₀ P₁ Q₀)
  (after_zero E D m F hF H hH p q x y P Q P₀ P₁ Q₀)
  (after_one E D m F hF H hH p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem beforePath_body : pathApp (beforePath E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁) =
    totalBody D (homogeneousConcat F hF p q) (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀) :=
  pathApp_lam _
    (totalBody_zero D (homogeneousConcat F hF p q) (Term.map (fiberMap E D m a) x)
      (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
      (before_zero E D m F hF G hG p q x y P Q P₀ P₁ Q₀))
    (totalBody_one D (homogeneousConcat F hF p q) (Term.map (fiberMap E D m c) z)
      (before E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
      (before_one E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁))

theorem afterPath_body : pathApp (afterPath E D m F hF H hH p q x y z P Q P₀ P₁ Q₀ Q₁) =
    totalBody D (homogeneousConcat F hF p q) (after E D m F hF H hH p q x y P Q P₀ P₁ Q₀) :=
  pathApp_lam _
    (totalBody_zero D (homogeneousConcat F hF p q) (Term.map (fiberMap E D m a) x)
      (after E D m F hF H hH p q x y P Q P₀ P₁ Q₀)
      (after_zero E D m F hF H hH p q x y P Q P₀ P₁ Q₀))
    (totalBody_one D (homogeneousConcat F hF p q) (Term.map (fiberMap E D m c) z)
      (after E D m F hF H hH p q x y P Q P₀ P₁ Q₀)
      (after_one E D m F hF H hH p q x y z P Q P₀ P₁ Q₀ Q₁))

private noncomputable def ofTransposedSquare {Ξ : Context.{u}} {B : Family Ξ}
    {v w : Term B} {r s : Term (homogeneousPath B v w)}
    (T : Term (reindex B (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ))))
    (hl : Term.reindex T (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)) =
      Term.reindex v (projection (interval Ξ)))
    (hr : Term.reindex T (liftSub (interval (total (interval Ξ))) (endpointSub Ξ true)) =
      Term.reindex w (projection (interval Ξ)))
    (h₀ : Term.reindex T (endpointSub (total (interval Ξ)) false) = pathApp r)
    (h₁ : Term.reindex T (endpointSub (total (interval Ξ)) true) = pathApp s) :
    Term (homogeneousPath (homogeneousPath B v w) r s) :=
  RelativeComparison.ofSquareBody (Term.reindex T (swapIntervals Ξ)) hl hr h₀ h₁

private theorem ofTransposedSquare_body {Ξ : Context.{u}} {B : Family Ξ}
    {v w : Term B} {r s : Term (homogeneousPath B v w)}
    (T : Term (reindex B (projection (interval (total (interval Ξ))) ≫ projection (interval Ξ))))
    (hl : Term.reindex T (liftSub (interval (total (interval Ξ))) (endpointSub Ξ false)) =
      Term.reindex v (projection (interval Ξ)))
    (hr : Term.reindex T (liftSub (interval (total (interval Ξ))) (endpointSub Ξ true)) =
      Term.reindex w (projection (interval Ξ)))
    (h₀ : Term.reindex T (endpointSub (total (interval Ξ)) false) = pathApp r)
    (h₁ : Term.reindex T (endpointSub (total (interval Ξ)) true) = pathApp s) :
    RelativeComparison.squareBody (ofTransposedSquare T hl hr h₀ h₁) = Term.reindex T (swapIntervals Ξ) :=
  RelativeComparison.squareBody_ofSquareBody _ _ _ _ _

noncomputable def totalCell : Term (homogeneousPath
    (homogeneousPath (sigma A D) (sigmaIntro a (Term.map (fiberMap E D m a) x))
      (sigmaIntro c (Term.map (fiberMap E D m c) z)))
    (beforePath E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁)
    (afterPath E D m F hF H hH p q x y z P Q P₀ P₁ Q₀ Q₁)) :=
  ofTransposedSquare (B := sigma A D)
    (r := beforePath E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁)
    (s := afterPath E D m F hF H hH p q x y z P Q P₀ P₁ Q₀ Q₁)
    (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (total_left E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (total_right E D m F hF G hG H hH p q x y z P Q P₀ P₁ Q₀ Q₁)
    ((total_zero E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀).trans
      (beforePath_body E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁).symm)
    ((total_one E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀).trans
      (afterPath_body E D m F hF H hH p q x y z P Q P₀ P₁ Q₀ Q₁).symm)

theorem totalCell_body : RelativeComparison.squareBody
    (totalCell E D m F hF G hG H hH p q x y z P Q P₀ P₁ Q₀ Q₁) =
    Term.reindex (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (swapIntervals Γ) :=
  ofTransposedSquare_body _ _ _ _ _

private theorem snd_of_eq {Ξ : Context.{u}} {B : Family Ξ} {C : Family (total B)}
    {s t : Term (sigma B C)} (h : s = t) : HEq (sigmaSnd s) (sigmaSnd t) := by
  cases h
  rfl

theorem totalCell_dependent_recovery : HEq (sigmaSnd
    (B := reindex D (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (Term.reindex (RelativeComparison.squareBody
      (totalCell E D m F hF G hG H hH p q x y z P Q P₀ P₁ Q₀ Q₁)) (swapIntervals Γ)))
    (pathApp (cell E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)) := by
  have hs := congrArg (fun t => Term.reindex t (swapIntervals Γ))
    (totalCell_body E D m F hF G hG H hH p q x y z P Q P₀ P₁ Q₀ Q₁)
  have ht := (Term.reindex_comp
    (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (swapIntervals Γ) (swapIntervals Γ)).trans
    (Term.reindex_id (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))
  exact (snd_of_eq (hs.trans ht)).trans
    ((heq_of_eq (total_second E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)).trans
      (heq_of_eq (cell_body E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)).symm)

theorem base_computation : Term.map
    (Functor.whiskerLeft ((projection (interval (total (interval Γ))) ≫ projection (interval Γ))).mapElements (PropositionExtension.first D))
    (RelativeComparison.squareBody (totalCell E D m F hF G hG H hH p q x y z P Q P₀ P₁ Q₀ Q₁)) =
    RelativeComparison.squareBody (homogeneousRefl (homogeneousConcat F hF p q)) := by
  rw [totalCell_body]
  rfl

end SquareKit.Cubical.Presheaf.DependentMappedPasting.FixedBase
