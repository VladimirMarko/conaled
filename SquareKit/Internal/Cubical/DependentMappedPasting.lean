import SquareKit.Internal.Cubical.DependentPathAssociativity
import SquareKit.Internal.Cubical.PiDomainIso

/-! Dependent components of actual mapped-composition comparisons. The first
projection is the chosen base comparison; all four faces retain total-path data. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.DependentMappedPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b c : Term (sigma A E)}
    (p : Term (homogeneousPath (sigma A E) a b)) (q : Term (homogeneousPath (sigma A E) b c))

def totalMap : sigma A E ⟶ sigma B D := sigmaSecondMap A m ≫ PiDomain.sigmaMap f D

theorem squareComparison_first :
    pathApp (NativeConcat.mappedSquareComparison f FA hFA FB hFB
      (homogeneousPathMap (PropositionExtension.first E) p)
      (homogeneousPathMap (PropositionExtension.first E) q)) =
    Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ)))).mapElements
      (NativeConcat.mapLine (a := Term.map (totalMap E D f m) a) (PropositionExtension.first D)
        (homogeneousPathMap (totalMap E D f m) q)))
      (pathApp (NativeConcat.mappedSquareComparison (totalMap E D f m)
        (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
        (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)) := by
  let Φ := totalMap E D f m
  let Fs := sigmaFilling FA hFA FE
  let hFs := sigmaFilling_lawful FA hFA FE hFE
  let Gs := sigmaFilling FB hFB FD
  let hGs := sigmaFilling_lawful FB hFB FD hFD
  let p₀ := homogeneousPathMap (PropositionExtension.first E) p
  let q₀ := homogeneousPathMap (PropositionExtension.first E) q
  let δ := NativeConcat.mapLine (a := Term.map Φ a) (PropositionExtension.first D)
    (homogeneousPathMap Φ q)
  let K := NativeConcat.filling (a := Term.map Φ a) (homogeneousPathMap Φ q) Gs hGs
  let L := NativeConcat.filling (a := Term.map f (Term.map (PropositionExtension.first E) a))
    (homogeneousPathMap f q₀) FB hFB
  have hK : K.Lawful := pathFilling_lawful _ (hGs.reindex _) _ _
  have hL : L.Lawful := pathFilling_lawful _ (hFB.reindex _) _ _
  have hδ : ∀ {Ξ : Context.{u}} (s : total (interval Ξ) ⟶ total (interval Γ)) (φ : Cofibration Ξ)
      (box : OpenBox (reindex (NativeConcat.line (a := Term.map Φ a) (homogeneousPathMap Φ q)) s) φ),
      L.fill s φ (box.map (Functor.whiskerLeft s.mapElements δ)) =
        Term.map (Functor.whiskerLeft s.mapElements δ) (K.fill s φ box) :=
    fun s φ box => NativeConcat.mapLine_filling (PropositionExtension.first D) Gs hGs FB hFB
      (fun _ _ _ => rfl) (a := Term.map Φ a) (homogeneousPathMap Φ q) s φ box
  apply RelativeFillingComparison.comparison_body_map_congr δ K hK L hL hδ
    (Cofibration.bot Γ)
  · have h := NativeConcat.squarePath_map (PropositionExtension.first E) Fs hFs FA hFA
      (fun _ _ _ => rfl) p q
    exact congrArg (Term.map (NativeConcat.mapLine (a := Term.map (PropositionExtension.first E) a)
      f q₀)) h
  · have hb := (pathApp_one (NativeConcat.mappedSquareComparison f FA hFA FB hFB p₀ q₀)).symm.trans
      (NativeConcat.mappedSquareComparison_one f FA hFA FB hFB p₀ q₀)
    have ht := (pathApp_one (NativeConcat.mappedSquareComparison Φ Fs hFs Gs hGs p q)).symm.trans
      (NativeConcat.mappedSquareComparison_one Φ Fs hFs Gs hGs p q)
    have hm := NativeConcat.squarePath_map (PropositionExtension.first D) Gs hGs FB hFB
      (fun _ _ _ => rfl) (homogeneousPathMap Φ p) (homogeneousPathMap Φ q)
    exact hb.trans (hm.trans (congrArg (Term.map δ) ht).symm)

theorem comparisonCube_first :
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval (total (interval Γ))))) ≫
        projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements
      (PropositionExtension.first D))
      (NativeConcat.comparisonCube (totalMap E D f m)
        (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
        (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q) =
    NativeConcat.comparisonCube f FA hFA FB hFB
      (homogeneousPathMap (PropositionExtension.first E) p)
      (homogeneousPathMap (PropositionExtension.first E) q) := by
  have h := squareComparison_first E D f m FA hFA FE hFE FB hFB FD hFD p q
  apply Term.ext
  intro z
  let w := (projection (interval (total (interval (total (interval Γ)))))).mapElements.obj z
  let v := (projection (interval (total (interval Γ)))).mapElements.obj w
  exact (congrArg (fun t => (t.val w).val.val (𝟙 v) z.val.2) h).symm

theorem comparison_first :
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements
      (PropositionExtension.first D))
      (RelativeComparison.squareBody (NativeConcat.mappedConcat (totalMap E D f m)
        (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
        (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)) =
    RelativeComparison.squareBody (NativeConcat.mappedConcat f FA hFA FB hFB
      (homogeneousPathMap (PropositionExtension.first E) p)
      (homogeneousPathMap (PropositionExtension.first E) q)) := by
  let σ := liftSub (interval (total (interval (total (interval Γ)))))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true))
  have h := congrArg (fun t => t.reindex σ)
    (comparisonCube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
  have hs := NativeConcat.comparisonCube_top (totalMap E D f m)
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q
  have ht := NativeConcat.comparisonCube_top f FA hFA FB hFB
    (homogeneousPathMap (PropositionExtension.first E) p)
    (homogeneousPathMap (PropositionExtension.first E) q)
  exact (congrArg (Term.map (Functor.whiskerLeft
    (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements
    (PropositionExtension.first D))) hs).symm.trans (h.trans ht)

noncomputable def totalSquare : Term (sigma
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))) :=
  RelativeComparison.squareBody (NativeConcat.mappedConcat (totalMap E D f m)
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)

noncomputable def baseSquare := RelativeComparison.squareBody
  (NativeConcat.mappedConcat f FA hFA FB hFB
    (homogeneousPathMap (PropositionExtension.first E) p)
    (homogeneousPathMap (PropositionExtension.first E) q))

theorem first : baseSquare E f FA hFA FB hFB p q =
    sigmaFst (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q) :=
  (comparison_first E D f m FA hFA FE hFE FB hFB FD hFD p q).symm

noncomputable def square : Term (reindex
    (reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (pair (𝟙 _) (baseSquare E f FA hFA FB hFB p q))) :=
  Term.sigmaSndOver (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)

theorem reconstruct : sigmaIntro
    (baseSquare E f FA hFA FB hFB p q) (square E D f m FA hFA FE hFE FB hFB FD hFD p q) =
    totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q :=
  Term.sigmaIntro_sigmaSndOver _ _ (first E D f m FA hFA FE hFE FB hFB FD hFD p q)

theorem square_left : HEq
    ((square E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex
      (endpointSub (total (interval Γ)) false))
    ((sigmaSnd (Term.map (totalMap E D f m) a)).reindex (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (endpointSub (total (interval Γ)) false)
    ((Term.map (totalMap E D f m) a).reindex (projection (interval Γ)))
    (RelativeComparison.squareBody_start _)

theorem square_right : HEq
    ((square E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex
      (endpointSub (total (interval Γ)) true))
    ((sigmaSnd (Term.map (totalMap E D f m) c)).reindex (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (endpointSub (total (interval Γ)) true)
    ((Term.map (totalMap E D f m) c).reindex (projection (interval Γ)))
    (RelativeComparison.squareBody_finish _)

noncomputable def beforeBody : Term (sigma (reindex B (projection (interval Γ)))
    (reindex D (liftSub B (projection (interval Γ))))) :=
  pathApp (homogeneousPathMap (totalMap E D f m)
    (homogeneousConcat (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p q))
noncomputable def afterBody : Term (sigma (reindex B (projection (interval Γ)))
    (reindex D (liftSub B (projection (interval Γ))))) :=
  pathApp (homogeneousConcat (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD)
    (homogeneousPathMap (totalMap E D f m) p) (homogeneousPathMap (totalMap E D f m) q))

theorem square_zero : HEq
    ((square E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
    (sigmaSnd (B := reindex D (liftSub B (projection (interval Γ))))
      (beforeBody E D f m FA hFA FE hFE p q)) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false))
    (beforeBody E D f m FA hFA FE hFE p q) (RelativeComparison.squareBody_zero _)

theorem square_one : HEq
    ((square E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (sigmaSnd (B := reindex D (liftSub B (projection (interval Γ))))
      (afterBody E D f m FB hFB FD hFD p q)) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true))
    (afterBody E D f m FB hFB FD hFD p q) (RelativeComparison.squareBody_one _)

end SquareKit.Cubical.Presheaf.DependentMappedPasting

namespace SquareKit.Cubical.Presheaf.DependentMappedPasting.Sections
open CategoryTheory NativeTransportComposition DependentPasting
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    {a b : Term A} (p : Term (homogeneousPath A a b))
    (x : Term (fiber E a)) (y : Term (fiber E b)) (P : Term (line E p))
    (P₀ : P.reindex (endpointSub Γ false) = x.convert (line_zero E p).symm)
    (P₁ : (P.reindex (endpointSub Γ true)).convert (line_one E p) = y)

def fiberMap (a : Term A) : fiber E a ⟶ fiber D (Term.map f a) :=
  Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements m

def sectionMap : line E p ⟶ line D (homogeneousPathMap f p) :=
  Functor.whiskerLeft (lineMap p).mapElements m

private theorem map_reindex_convert {Ξ Ω : Context.{u}} {X Y : Family Ξ}
    (e : X ⟶ Y) {s t : Ω ⟶ Ξ} (h : s = t) (v : Term (reindex X s)) :
    Term.map (Functor.whiskerLeft t.mapElements e) (v.convert (congrArg (reindex X) h)) =
    (Term.map (Functor.whiskerLeft s.mapElements e) v).convert (congrArg (reindex Y) h) := by
  cases h
  rfl

theorem sectionMap_zero :
    Term.map (fiberMap E D f m a) ((P.reindex (endpointSub Γ false)).convert (line_zero E p)) =
    ((Term.map (sectionMap E D f m p) P).reindex (endpointSub Γ false)).convert
      (line_zero D (homogeneousPathMap f p)) := by
  have h : endpointSub Γ false ≫ lineMap p = pair (𝟙 Γ) a := by
    exact congrArg (pair (𝟙 Γ)) (pathApp_zero p)
  exact map_reindex_convert m h (P.reindex (endpointSub Γ false))

theorem sectionMap_one :
    Term.map (fiberMap E D f m b) ((P.reindex (endpointSub Γ true)).convert (line_one E p)) =
    ((Term.map (sectionMap E D f m p) P).reindex (endpointSub Γ true)).convert
      (line_one D (homogeneousPathMap f p)) := by
  have h : endpointSub Γ true ≫ lineMap p = pair (𝟙 Γ) b := by
    exact congrArg (pair (𝟙 Γ)) (pathApp_one p)
  exact map_reindex_convert m h (P.reindex (endpointSub Γ true))

include P₀ in
theorem mapped_zero : (Term.map (sectionMap E D f m p) P).reindex (endpointSub Γ false) =
    (Term.map (fiberMap E D f m a) x).convert (line_zero D (homogeneousPathMap f p)).symm := by
  have hp : (P.reindex (endpointSub Γ false)).convert (line_zero E p) = x :=
    (congrArg (Term.convert (line_zero E p)) P₀).trans
      (Term.convert_symm (line_zero E p).symm x)
  have h := (sectionMap_zero E D f m p P).symm.trans
    (congrArg (Term.map (fiberMap E D f m a)) hp)
  exact (Term.convert_symm (line_zero D (homogeneousPathMap f p)) _).symm.trans
    (congrArg (Term.convert (line_zero D (homogeneousPathMap f p)).symm) h)

include P₁ in
theorem mapped_one : ((Term.map (sectionMap E D f m p) P).reindex (endpointSub Γ true)).convert
    (line_one D (homogeneousPathMap f p)) = Term.map (fiberMap E D f m b) y :=
  (sectionMap_one E D f m p P).symm.trans (congrArg (Term.map (fiberMap E D f m b)) P₁)

theorem map_totalPath : homogeneousPathMap (totalMap E D f m) (totalPath E p x y P P₀ P₁) =
    totalPath D (homogeneousPathMap f p)
      (Term.map (fiberMap E D f m a) x) (Term.map (fiberMap E D f m b) y)
      (Term.map (sectionMap E D f m p) P)
      (mapped_zero E D f m p x P P₀) (mapped_one E D f m p y P P₁) := by
  apply pathApp_injective
  rfl

end SquareKit.Cubical.Presheaf.DependentMappedPasting.Sections

namespace SquareKit.Cubical.Presheaf.DependentMappedPasting.Sections
open CategoryTheory NativeTransportComposition DependentPasting
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber E a)) (y : Term (fiber E b)) (z : Term (fiber E c))
    (P : Term (line E p)) (Q : Term (line E q))
    (P₀ : P.reindex (endpointSub Γ false) = x.convert (line_zero E p).symm)
    (P₁ : (P.reindex (endpointSub Γ true)).convert (line_one E p) = y)
    (Q₀ : Q.reindex (endpointSub Γ false) = y.convert (line_zero E q).symm)
    (Q₁ : (Q.reindex (endpointSub Γ true)).convert (line_one E q) = z)

noncomputable def before := Term.map (sectionMap E D f m (homogeneousConcat FA hFA p q))
  (composite FA hFA E FE hFE p q x y P Q P₀ P₁ Q₀)
noncomputable def after := composite FB hFB D FD hFD (homogeneousPathMap f p) (homogeneousPathMap f q)
  (Term.map (fiberMap E D f m a) x) (Term.map (fiberMap E D f m b) y)
  (Term.map (sectionMap E D f m p) P) (Term.map (sectionMap E D f m q) Q)
  (mapped_zero E D f m p x P P₀) (mapped_one E D f m p y P P₁)
  (mapped_zero E D f m q y Q Q₀)

theorem map_totalBody : Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (totalMap E D f m)) (totalBody E p P) =
    totalBody D (homogeneousPathMap f p) (Term.map (sectionMap E D f m p) P) := rfl

theorem before_body : beforeBody E D f m FA hFA FE hFE
    (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁) =
    totalBody D (homogeneousPathMap f (homogeneousConcat FA hFA p q))
      (before E D f m FA hFA FE hFE p q x y P Q P₀ P₁ Q₀) := by
  have h := congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (totalMap E D f m))) (total_composite_body FA hFA E FE hFE p q x y z P Q P₀ P₁ Q₀ Q₁)
  exact h.trans (map_totalBody E D f m (homogeneousConcat FA hFA p q)
    (composite FA hFA E FE hFE p q x y P Q P₀ P₁ Q₀))

private theorem concat_body_congr {Ξ : Context.{u}} {M : Family Ξ}
    (K : Filling M) (hK : K.Lawful) {a b c : Term M}
    (p p' : Term (homogeneousPath M a b)) (q q' : Term (homogeneousPath M b c))
    (hp : p = p') (hq : q = q') (t : Term (reindex M (projection (interval Ξ))))
    (ht : pathApp (homogeneousConcat K hK p' q') = t) :
    pathApp (homogeneousConcat K hK p q) = t :=
  (congrArg pathApp (congrArg₂ (homogeneousConcat K hK) hp hq)).trans ht

theorem after_body : afterBody E D f m FB hFB FD hFD
    (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁) =
    totalBody D (homogeneousConcat FB hFB (homogeneousPathMap f p) (homogeneousPathMap f q))
      (after E D f m FB hFB FD hFD p q x y P Q P₀ P₁ Q₀) := by
  have hp := map_totalPath E D f m p x y P P₀ P₁
  have hq := map_totalPath E D f m q y z Q Q₀ Q₁
  have ht := total_composite_body FB hFB D FD hFD (homogeneousPathMap f p) (homogeneousPathMap f q)
    (Term.map (fiberMap E D f m a) x) (Term.map (fiberMap E D f m b) y)
    (Term.map (fiberMap E D f m c) z)
    (Term.map (sectionMap E D f m p) P) (Term.map (sectionMap E D f m q) Q)
    (mapped_zero E D f m p x P P₀) (mapped_one E D f m p y P P₁)
    (mapped_zero E D f m q y Q Q₀) (mapped_one E D f m q z Q Q₁)
  exact concat_body_congr (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD)
    _ _ _ _ hp hq _ ht

theorem base_eq : baseSquare E f FA hFA FB hFB
    (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁) =
    RelativeComparison.squareBody (NativeConcat.mappedConcat f FA hFA FB hFB p q) := by
  unfold baseSquare
  rw [totalPath_first, totalPath_first]
  rfl

theorem first : RelativeComparison.squareBody (NativeConcat.mappedConcat f FA hFA FB hFB p q) =
    sigmaFst (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁)) :=
  (base_eq E f FA hFA FB hFB p q x y z P Q P₀ P₁ Q₀ Q₁).symm.trans
    (DependentMappedPasting.first E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))

noncomputable def cell : Term (reindex
    (reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (pair (𝟙 _) (RelativeComparison.squareBody (NativeConcat.mappedConcat f FA hFA FB hFB p q)))) :=
  Term.sigmaSndOver (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
    (RelativeComparison.squareBody (NativeConcat.mappedConcat f FA hFA FB hFB p q))
    (first E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem cell_face {Δ : Context.{u}}
    (σ : Δ ⟶ total (interval (total (interval Γ))))
    (v : Term (reindex B (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (V : Term (reindex D (pair (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ)) v)))
    (hv : Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁)) σ =
      sigmaIntro (B := reindex D (liftSub B
        (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) v V) :
    HEq ((cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁).reindex σ) V :=
  Term.sigmaSndOver_reindex
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
    (RelativeComparison.squareBody (NativeConcat.mappedConcat f FA hFA FB hFB p q))
    (first E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)
    σ (sigmaIntro v V) hv

theorem cell_top_face (ε : Bool)
    (v : Term (homogeneousPath B (Term.map f a) (Term.map f c))) (V : Term (line D v))
    (hv : Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) = totalBody D v V) :
    HEq ((cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ ε))) V :=
  cell_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁
    (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) (pathApp v) V hv

theorem total_zero : Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
    (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    totalBody D (homogeneousPathMap f (homogeneousConcat FA hFA p q)) (before E D f m FA hFA FE hFE p q x y P Q P₀ P₁ Q₀) :=
  (RelativeComparison.squareBody_zero _).trans
    (before_body E D f m FA hFA FE hFE p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem cell_zero : HEq
    ((cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
    (before E D f m FA hFA FE hFE p q x y P Q P₀ P₁ Q₀) :=
  cell_top_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁ false
    (homogeneousPathMap f (homogeneousConcat FA hFA p q)) (before E D f m FA hFA FE hFE p q x y P Q P₀ P₁ Q₀)
    (total_zero E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem total_one : Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
    (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    totalBody D (homogeneousConcat FB hFB (homogeneousPathMap f p) (homogeneousPathMap f q)) (after E D f m FB hFB FD hFD p q x y P Q P₀ P₁ Q₀) :=
  (RelativeComparison.squareBody_one _).trans
    (after_body E D f m FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem cell_one : HEq
    ((cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (after E D f m FB hFB FD hFD p q x y P Q P₀ P₁ Q₀) :=
  cell_top_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁ true
    (homogeneousConcat FB hFB (homogeneousPathMap f p) (homogeneousPathMap f q)) (after E D f m FB hFB FD hFD p q x y P Q P₀ P₁ Q₀)
    (total_one E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem cell_left : HEq
    ((cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁).reindex
      (endpointSub (total (interval Γ)) false))
    ((Term.map (fiberMap E D f m a) x).reindex (projection (interval Γ))) :=
  cell_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁
    (endpointSub (total (interval Γ)) false) ((Term.map f a).reindex (projection (interval Γ)))
    ((Term.map (fiberMap E D f m a) x).reindex (projection (interval Γ)))
    (RelativeComparison.squareBody_start _)

theorem cell_right : HEq
    ((cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁).reindex
      (endpointSub (total (interval Γ)) true))
    ((Term.map (fiberMap E D f m c) z).reindex (projection (interval Γ))) :=
  cell_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁
    (endpointSub (total (interval Γ)) true) ((Term.map f c).reindex (projection (interval Γ)))
    ((Term.map (fiberMap E D f m c) z).reindex (projection (interval Γ)))
    (RelativeComparison.squareBody_finish _)

end SquareKit.Cubical.Presheaf.DependentMappedPasting.Sections

namespace SquareKit.Cubical.Presheaf.DependentMappedPasting
open CategoryTheory
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b c : Term (sigma A E)}
    (p : Term (homogeneousPath (sigma A E) a b)) (q : Term (homogeneousPath (sigma A E) b c))
    (σ : Δ ⟶ Γ)
theorem totalSquare_reindex :
    totalSquare (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
      (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
      (FA.reindex σ) (hFA.reindex σ) (FE.reindex (liftSub A σ)) (hFE.reindex _)
      (FB.reindex σ) (hFB.reindex σ) (FD.reindex (liftSub B σ)) (hFD.reindex _)
      (homogeneousReindex p σ) (homogeneousReindex q σ) =
    Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
      (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)) := by
  exact NativeConcat.mappedConcat_square_reindex (totalMap E D f m)
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q σ

theorem baseSquare_reindex :
    baseSquare (reindex E (liftSub A σ)) (Functor.whiskerLeft σ.mapElements f)
      (FA.reindex σ) (hFA.reindex σ) (FB.reindex σ) (hFB.reindex σ)
      (homogeneousReindex p σ) (homogeneousReindex q σ) =
    Term.reindex (baseSquare E f FA hFA FB hFB p q) (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)) :=
  NativeConcat.mappedConcat_square_reindex f FA hFA FB hFB
    (homogeneousPathMap (PropositionExtension.first E) p)
    (homogeneousPathMap (PropositionExtension.first E) q) σ

private theorem sndOver_heq {Ξ : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (s : Term (sigma X Y)) (t : Term X) (h : t = sigmaFst s) :
    HEq (Term.sigmaSndOver s t h) (sigmaSnd s) := by
  cases h
  rfl

theorem square_reindex : HEq
    (Term.reindex (square E D f m FA hFA FE hFE FB hFB FD hFD p q)
      (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)))
    (square (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
      (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
      (FA.reindex σ) (hFA.reindex σ) (FE.reindex (liftSub A σ)) (hFE.reindex _)
      (FB.reindex σ) (hFB.reindex σ) (FD.reindex (liftSub B σ)) (hFD.reindex _)
      (homogeneousReindex p σ) (homogeneousReindex q σ)) := by
  have hn := totalSquare_reindex E D f m FA hFA FE hFE FB hFB FD hFD p q σ
  have h := Term.sigmaSndOver_reindex
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (liftSub (interval (total (interval Γ))) (liftSub (interval Γ) σ)) _ hn.symm
  exact h.trans (sndOver_heq _ _
    (first (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
      (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
      (FA.reindex σ) (hFA.reindex σ) (FE.reindex (liftSub A σ)) (hFE.reindex _)
      (FB.reindex σ) (hFB.reindex σ) (FD.reindex (liftSub B σ)) (hFD.reindex _)
      (homogeneousReindex p σ) (homogeneousReindex q σ))).symm

end SquareKit.Cubical.Presheaf.DependentMappedPasting

namespace SquareKit.Cubical.Presheaf.DependentMappedPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b c : Term (sigma A E)}
    (p : Term (homogeneousPath (sigma A E) a b)) (q : Term (homogeneousPath (sigma A E) b c))

noncomputable def totalCube : Term (sigma
    (reindex B (projection (interval (total (interval (total (interval Γ))))) ≫
      projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫
      projection (interval (total (interval Γ))) ≫ projection (interval Γ))))) := NativeConcat.comparisonCube (totalMap E D f m)
  (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
  (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q
noncomputable def baseCube := NativeConcat.comparisonCube f FA hFA FB hFB
  (homogeneousPathMap (PropositionExtension.first E) p)
  (homogeneousPathMap (PropositionExtension.first E) q)
theorem cube_first : baseCube E f FA hFA FB hFB p q =
    sigmaFst (totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q) :=
  (comparisonCube_first E D f m FA hFA FE hFE FB hFB FD hFD p q).symm
noncomputable def cube := Term.sigmaSndOver
  (totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q)
  (baseCube E f FA hFA FB hFB p q) (cube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
theorem cube_reconstruct : sigmaIntro (baseCube E f FA hFA FB hFB p q)
    (cube E D f m FA hFA FE hFE FB hFB FD hFD p q) =
    totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q :=
  Term.sigmaIntro_sigmaSndOver _ _ (cube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
theorem cube_top : HEq
    ((cube E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex
      (liftSub (interval (total (interval (total (interval Γ)))))
        (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (square E D f m FA hFA FE hFE FB hFB FD hFD p q) := by
  have h := Term.sigmaSndOver_reindex
    (totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseCube E f FA hFA FB hFB p q) (cube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (liftSub (interval (total (interval (total (interval Γ)))))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (NativeConcat.comparisonCube_top (totalMap E D f m)
      (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
      (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)
  have h' := Term.sigmaSndOver_reindex
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (𝟙 _) (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q) rfl
  exact h.trans h'.symm
theorem cube_left : HEq
    ((cube E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex (endpointSub (total (interval (total (interval Γ)))) false))
    (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) ((Term.map (totalMap E D f m) a).reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q) (baseCube E f FA hFA FB hFB p q) (cube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (endpointSub (total (interval (total (interval Γ)))) false) ((Term.map (totalMap E D f m) a).reindex (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (NativeConcat.comparisonCube_left (totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)

theorem cube_right : HEq
    ((cube E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex (endpointSub (total (interval (total (interval Γ)))) true))
    (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) ((pathApp (homogeneousPathMap (totalMap E D f m) q)).reindex (projection (interval (total (interval Γ)))))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q) (baseCube E f FA hFA FB hFB p q) (cube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (endpointSub (total (interval (total (interval Γ)))) true) ((pathApp (homogeneousPathMap (totalMap E D f m) q)).reindex (projection (interval (total (interval Γ)))))
    (NativeConcat.comparisonCube_right (totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)

theorem cube_zero : HEq
    ((cube E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) false)))
    (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements (totalMap E D f m)) (NativeConcat.square (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p q))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q) (baseCube E f FA hFA FB hFB p q) (cube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) false)) (Term.map (Functor.whiskerLeft (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements (totalMap E D f m)) (NativeConcat.square (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) p q))
    (NativeConcat.comparisonCube_zero (totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)

theorem cube_one : HEq
    ((cube E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) true)))
    (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (NativeConcat.square (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) (homogeneousPathMap (totalMap E D f m) p) (homogeneousPathMap (totalMap E D f m) q))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q) (baseCube E f FA hFA FB hFB p q) (cube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (liftSub (interval (total (interval (total (interval Γ))))) (endpointSub (total (interval Γ)) true)) (NativeConcat.square (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) (homogeneousPathMap (totalMap E D f m) p) (homogeneousPathMap (totalMap E D f m) q))
    (NativeConcat.comparisonCube_one (totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)

theorem cube_cap : HEq
    ((cube E D f m FA hFA FE hFE FB hFB FD hFD p q).reindex (liftSub (interval (total (interval (total (interval Γ))))) (liftSub (interval (total (interval Γ))) (endpointSub Γ false))))
    (sigmaSnd (B := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) ((pathApp (homogeneousPathMap (totalMap E D f m) p)).reindex (liftSub (interval Γ) (projection (interval Γ))))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))) (Y := reindex D (liftSub B (projection (interval (total (interval (total (interval Γ))))) ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalCube E D f m FA hFA FE hFE FB hFB FD hFD p q) (baseCube E f FA hFA FB hFB p q) (cube_first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (liftSub (interval (total (interval (total (interval Γ))))) (liftSub (interval (total (interval Γ))) (endpointSub Γ false))) ((pathApp (homogeneousPathMap (totalMap E D f m) p)).reindex (liftSub (interval Γ) (projection (interval Γ))))
    (NativeConcat.comparisonCube_cap (totalMap E D f m) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE) (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) p q)

end SquareKit.Cubical.Presheaf.DependentMappedPasting
