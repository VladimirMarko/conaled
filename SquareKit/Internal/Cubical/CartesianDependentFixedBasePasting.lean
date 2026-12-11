import SquareKit.Internal.Cubical.CartesianDependentMappedPasting
import SquareKit.Internal.Cubical.CartesianNativeHigherPathBodies
/-! Naturality of dependent composition under a fiber map over one fixed base path.
The source and target fillings remain independent. All four faces and total-path
assembly are retained, with reflexive first projection. -/

set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.DependentMappedPasting.FixedBase
open CategoryTheory DependentPasting
universe u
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

def fiberMap (v : Term A) := Sections.fiberMap E D (𝟙 A) m v
def sectionMap {v w : Term A} (s : Term (homogeneousPath A v w)) :=
  Sections.sectionMap E D (𝟙 A) m s

noncomputable def before := Term.map (sectionMap E D m (homogeneousConcat F hF p q))
  (composite F hF E G p q x y P Q P₀ P₁ Q₀)
noncomputable def after := composite F hF D H p q
  (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m b) y)
  (Term.map (sectionMap E D m p) P) (Term.map (sectionMap E D m q) Q)
  (Sections.mapped_zero E D (𝟙 A) m p x P P₀)
  (Sections.mapped_one E D (𝟙 A) m p y P P₁)
  (Sections.mapped_zero E D (𝟙 A) m q y Q Q₀)

private theorem map_convert {Ξ Ω : Context.{u}} {B C : Family Ω} (e : B ⟶ C)
    (s t : Ξ ⟶ Ω) (hst : s = t)
    (hB : reindex B s = reindex B t) (hC : reindex C s = reindex C t)
    (v : Term (reindex B s)) :
    Term.map (Functor.whiskerLeft t.mapElements e) (Term.convert hB v) =
      Term.convert hC (Term.map (Functor.whiskerLeft s.mapElements e) v) := by
  cases hst
  rfl

noncomputable def squareMap := Functor.whiskerLeft (DependentPasting.squareMap F p q).mapElements m

theorem left_map : Term.map (Functor.whiskerLeft (DependentSquare.side false).mapElements
    (squareMap E D m F p q)) (left F hF E p q x) =
    left F hF D p q (Term.map (fiberMap E D m a) x) := by
  refine map_convert m
    (pair (projection (interval Γ)) (Term.reindex a (projection (interval Γ))))
    (DependentSquare.side false ≫ DependentPasting.squareMap F p q) ?_
    (squareFamily_left F hF E p q).symm (squareFamily_left F hF D p q).symm
    (Term.reindex x (projection (interval Γ)))
  exact congrArg (pair (projection (interval Γ)))
    (NativeSquare.fill_left F hF false _ _ _ _ _).symm

theorem right_map : Term.map (Functor.whiskerLeft (DependentSquare.side true).mapElements
    (squareMap E D m F p q)) (right F hF E p q Q) =
    right F hF D p q (Term.map (sectionMap E D m q) Q) := by
  refine map_convert m (pair (projection (interval Γ)) (pathApp q))
    (DependentSquare.side true ≫ DependentPasting.squareMap F p q) ?_
    (squareFamily_right F hF E p q).symm (squareFamily_right F hF D p q).symm Q
  exact congrArg (pair (projection (interval Γ)))
    (NativeSquare.fill_right F hF false _ _ _ _ _).symm

theorem bottom_map : Term.map (Functor.whiskerLeft (endpointSub (total (interval Γ)) false).mapElements
    (squareMap E D m F p q)) (bottom F hF E p q P) =
    bottom F hF D p q (Term.map (sectionMap E D m p) P) := by
  refine map_convert m (pair (projection (interval Γ)) (pathApp p))
    (endpointSub (total (interval Γ)) false ≫ DependentPasting.squareMap F p q) ?_
    (squareFamily_zero F hF E p q).symm (squareFamily_zero F hF D p q).symm P
  exact congrArg (pair (projection (interval Γ)))
    (NativeSquare.fill_source F hF false _ _ _ _ _).symm

noncomputable def rawComparison := DependentSquare.mapComparison (squareMap E D m F p q)
  (left F hF E p q x) (right F hF E p q Q) (bottom F hF E p q P)
  (bottom_zero F hF E p q x P P₀) (bottom_one F hF E p q y P Q P₁ Q₀)
  (G.reindex (DependentPasting.squareMap F p q)) (H.reindex (DependentPasting.squareMap F p q))
  (hG.reindex _) (hH.reindex _)

theorem raw_target : Term.reindex
    (pathApp (rawComparison E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))
    (endpointSub (total (interval (total (interval Γ)))) true) =
    filled F hF D H p q (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m b) y)
      (Term.map (sectionMap E D m p) P) (Term.map (sectionMap E D m q) Q)
      (Sections.mapped_zero E D (𝟙 A) m p x P P₀)
      (Sections.mapped_one E D (𝟙 A) m p y P P₁)
      (Sections.mapped_zero E D (𝟙 A) m q y Q Q₀) := by
  have h := pathApp_one (rawComparison E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
  dsimp only [rawComparison] at h
  simpa only [rawComparison, filled, left_map, right_map, bottom_map] using h

noncomputable def comparison : Term (homogeneousPath (squareFamily F D p q)
    (Term.map (squareMap E D m F p q) (filled F hF E G p q x y P Q P₀ P₁ Q₀))
    (filled F hF D H p q (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m b) y)
      (Term.map (sectionMap E D m p) P) (Term.map (sectionMap E D m q) Q)
      (Sections.mapped_zero E D (𝟙 A) m p x P P₀)
      (Sections.mapped_one E D (𝟙 A) m p y P P₁)
      (Sections.mapped_zero E D (𝟙 A) m q y Q Q₀))) :=
  pathLam (pathApp (rawComparison E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))
    (pathApp_zero _) (raw_target E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)

noncomputable def cell : Term (homogeneousPath (line D (homogeneousConcat F hF p q))
    (before E D m F hF G p q x y P Q P₀ P₁ Q₀)
    (after E D m F hF H p q x y P Q P₀ P₁ Q₀)) :=
  homogeneousReindex (comparison E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) true)

theorem cell_zero : Term.reindex
    (pathApp (cell E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))
    (endpointSub (total (interval Γ)) false) = before E D m F hF G p q x y P Q P₀ P₁ Q₀ :=
  pathApp_zero _

theorem cell_one : Term.reindex
    (pathApp (cell E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))
    (endpointSub (total (interval Γ)) true) = after E D m F hF H p q x y P Q P₀ P₁ Q₀ :=
  pathApp_one _

theorem cell_endpoint (ε : Bool) : Term.reindex
    (pathApp (cell E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))
    (intervalSub (endpointSub Γ ε)) =
    Term.reindex (Term.reindex (before E D m F hF G p q x y P Q P₀ P₁ Q₀)
      (endpointSub Γ ε)) (projection (interval Γ)) := by
  apply Term.ext
  intro w
  let v := (endpointSub (total (interval Γ)) true).mapElements.obj
    ((endpointSub Γ ε).mapElements.obj ((projection (interval Γ)).mapElements.obj w))
  have hv : ((DependentSquare.face (Γ := Γ)).reindex
      (projection (interval (total (interval Γ))))).Holds v := by
    cases ε
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h := DependentSquare.mapComparison_tube (squareMap E D m F p q)
    (left F hF E p q x) (right F hF E p q Q) (bottom F hF E p q P)
    (bottom_zero F hF E p q x P P₀) (bottom_one F hF E p q y P Q P₁ Q₀)
    (G.reindex (DependentPasting.squareMap F p q)) (H.reindex (DependentPasting.squareMap F p q))
    (hG.reindex _) (hH.reindex _) v hv (𝟙 v) w.val.2
  have hf := (hG.reindex (DependentPasting.squareMap F p q)).fills (𝟙 _)
    (DependentSquare.face (Γ := Γ)) (endpoint (total (interval Γ)) false)
    (DependentSquare.box (squareFamily F E p q) (left F hF E p q x)
      (right F hF E p q Q) (bottom F hF E p q P)
      (bottom_zero F hF E p q x P P₀) (bottom_one F hF E p q y P Q P₁ Q₀))
  exact h.trans (congrArg ((squareMap E D m F p q).app v) (hf.2 v hv)).symm

include hG in
theorem before_zero : Term.reindex (before E D m F hF G p q x y P Q P₀ P₁ Q₀)
    (endpointSub Γ false) = Term.convert (line_zero D (homogeneousConcat F hF p q)).symm
      (Term.map (fiberMap E D m a) x) :=
  Sections.mapped_zero E D (𝟙 A) m (homogeneousConcat F hF p q) x _
    (composite_zero F hF E G hG p q x y P Q P₀ P₁ Q₀)

include hG Q₁ in
theorem before_one : Term.convert (line_one D (homogeneousConcat F hF p q))
    (Term.reindex (before E D m F hF G p q x y P Q P₀ P₁ Q₀) (endpointSub Γ true)) =
    Term.map (fiberMap E D m c) z :=
  Sections.mapped_one E D (𝟙 A) m (homogeneousConcat F hF p q) z _
    (composite_one F hF E G hG p q x y z P Q P₀ P₁ Q₀ Q₁)

noncomputable def totalSquare : Term (sigma (reindex A (NativeSquare.squareBase Γ))
    (reindex D (liftSub A (NativeSquare.squareBase Γ)))) :=
  sigmaIntro (Term.reindex (pathApp (homogeneousConcat F hF p q))
    (projection (interval (total (interval Γ)))))
    (pathApp (cell E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀))

theorem total_first : sigmaFst (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) =
    Term.reindex (pathApp (homogeneousConcat F hF p q))
      (projection (interval (total (interval Γ)))) := rfl

theorem total_second : sigmaSnd (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) =
    pathApp (cell E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) := rfl

theorem total_zero : Term.reindex (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) false) =
    totalBody D (homogeneousConcat F hF p q) (before E D m F hF G p q x y P Q P₀ P₁ Q₀) :=
  congrArg (sigmaIntro (B := reindex D (liftSub A (projection (interval Γ))))
    (pathApp (homogeneousConcat F hF p q)))
    (cell_zero E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)

theorem total_one : Term.reindex (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) true) =
    totalBody D (homogeneousConcat F hF p q) (after E D m F hF H p q x y P Q P₀ P₁ Q₀) :=
  congrArg (sigmaIntro (B := reindex D (liftSub A (projection (interval Γ))))
    (pathApp (homogeneousConcat F hF p q)))
    (cell_one E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)

theorem total_endpoint (ε : Bool) : Term.reindex
    (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (intervalSub (endpointSub Γ ε)) =
    Term.reindex (Term.reindex (totalBody D (homogeneousConcat F hF p q)
      (before E D m F hF G p q x y P Q P₀ P₁ Q₀)) (endpointSub Γ ε))
      (projection (interval Γ)) := by
  apply Term.ext
  intro w
  apply Sigma.ext
  · rfl
  exact heq_of_eq (congrArg (fun t => t.val w)
    (cell_endpoint E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ ε))

theorem total_left : Term.reindex
    (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (intervalSub (endpointSub Γ false)) =
    Term.reindex (sigmaIntro a (Term.map (fiberMap E D m a) x)) (projection (interval Γ)) :=
  (total_endpoint E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ false).trans
    (congrArg (fun t => Term.reindex t (projection (interval Γ)))
      (totalBody_zero D (homogeneousConcat F hF p q) _ _
        (before_zero E D m F hF G hG p q x y P Q P₀ P₁ Q₀)))

include Q₁ in
theorem total_right : Term.reindex
    (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (intervalSub (endpointSub Γ true)) =
    Term.reindex (sigmaIntro c (Term.map (fiberMap E D m c) z)) (projection (interval Γ)) :=
  (total_endpoint E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀ true).trans
    (congrArg (fun t => Term.reindex t (projection (interval Γ)))
      (totalBody_one D (homogeneousConcat F hF p q) _ _
        (before_one E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁)))

include hH in
theorem after_zero : Term.reindex (after E D m F hF H p q x y P Q P₀ P₁ Q₀)
    (endpointSub Γ false) = Term.convert (line_zero D (homogeneousConcat F hF p q)).symm
      (Term.map (fiberMap E D m a) x) :=
  composite_zero F hF D H hH p q _ _ _ _ _ _ _

include hH Q₁ in
theorem after_one : Term.convert (line_one D (homogeneousConcat F hF p q))
    (Term.reindex (after E D m F hF H p q x y P Q P₀ P₁ Q₀) (endpointSub Γ true)) =
    Term.map (fiberMap E D m c) z :=
  composite_one F hF D H hH p q _ _ _ _ _ _ _ _
    (Sections.mapped_one E D (𝟙 A) m q z Q Q₁)

noncomputable def beforePath := totalPath D (homogeneousConcat F hF p q)
  (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m c) z)
  (before E D m F hF G p q x y P Q P₀ P₁ Q₀)
  (before_zero E D m F hF G hG p q x y P Q P₀ P₁ Q₀)
  (before_one E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁)
noncomputable def afterPath := totalPath D (homogeneousConcat F hF p q)
  (Term.map (fiberMap E D m a) x) (Term.map (fiberMap E D m c) z)
  (after E D m F hF H p q x y P Q P₀ P₁ Q₀)
  (after_zero E D m F hF H hH p q x y P Q P₀ P₁ Q₀)
  (after_one E D m F hF H hH p q x y z P Q P₀ P₁ Q₀ Q₁)

noncomputable def totalCell : Term (homogeneousPath
    (homogeneousPath (sigma A D) (sigmaIntro a (Term.map (fiberMap E D m a) x))
      (sigmaIntro c (Term.map (fiberMap E D m c) z)))
    (beforePath E D m F hF G hG p q x y z P Q P₀ P₁ Q₀ Q₁)
    (afterPath E D m F hF H hH p q x y z P Q P₀ P₁ Q₀ Q₁)) :=
  RelativeComparison.ofSquareBody
    (Term.reindex (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (swapIntervals Γ))
    (total_left E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (total_right E D m F hF G hG H hH p q x y z P Q P₀ P₁ Q₀ Q₁)
    (total_zero E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)
    (total_one E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀)

theorem totalCell_body : RelativeComparison.squareBody
    (totalCell E D m F hF G hG H hH p q x y z P Q P₀ P₁ Q₀ Q₁) =
    Term.reindex (totalSquare E D m F hF G hG H hH p q x y P Q P₀ P₁ Q₀) (swapIntervals Γ) :=
  RelativeComparison.squareBody_ofSquareBody _ _ _ _ _

theorem base_computation : Term.map
    (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first D))
    (RelativeComparison.squareBody (totalCell E D m F hF G hG H hH p q x y z P Q P₀ P₁ Q₀ Q₁)) =
    RelativeComparison.squareBody (homogeneousRefl (homogeneousConcat F hF p q)) := by
  rw [totalCell_body]
  rfl

end SquareKit.Cubical.Cartesian.DependentMappedPasting.FixedBase
