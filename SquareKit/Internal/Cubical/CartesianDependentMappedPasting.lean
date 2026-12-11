import SquareKit.Internal.Cubical.CartesianDependentPathAssociativity
import SquareKit.Internal.Cubical.CartesianPiDomainIso

/-! Dependent components over the actual Cartesian congruence-composition square. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.DependentMappedPasting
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

theorem comparison_first :
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements
      (PropositionExtension.first D))
      (RelativeComparison.squareBody (PathMapCoherence.concat
        (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
        (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) (totalMap E D f m) p q)) =
    RelativeComparison.squareBody (PathMapCoherence.concat FA hFA FB hFB f
      (homogeneousPathMap (PropositionExtension.first E) p)
      (homogeneousPathMap (PropositionExtension.first E) q)) := by
  have hp := PathMapCoherence.concatSquareRaw_postmap
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) (totalMap E D f m) p q
    (PropositionExtension.first D) FB hFB (fun _ _ _ _ => rfl)
  have hs := PathMapCoherence.concatSquareRaw_premap FA hFA FB hFB f
    (PropositionExtension.first E) (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (fun _ _ _ _ => rfl) p q
  exact hp.trans hs

noncomputable def totalSquare : Term (sigma
    (reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))) :=
  RelativeComparison.squareBody (PathMapCoherence.concat
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD) (totalMap E D f m) p q)

noncomputable def baseSquare := RelativeComparison.squareBody
  (PathMapCoherence.concat FA hFA FB hFB f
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
    (Term.reindex (square E D f m FA hFA FE hFE FB hFB FD hFD p q)
      (endpointSub (total (interval Γ)) false))
    (Term.reindex (sigmaSnd (Term.map (totalMap E D f m) a)) (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (endpointSub (total (interval Γ)) false)
    (Term.reindex (Term.map (totalMap E D f m) a) (projection (interval Γ)))
    (RelativeComparison.squareBody_start _)

theorem square_right : HEq
    (Term.reindex (square E D f m FA hFA FE hFE FB hFB FD hFD p q)
      (endpointSub (total (interval Γ)) true))
    (Term.reindex (sigmaSnd (Term.map (totalMap E D f m) c)) (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (endpointSub (total (interval Γ)) true)
    (Term.reindex (Term.map (totalMap E D f m) c) (projection (interval Γ)))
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
    (Term.reindex (square E D f m FA hFA FE hFE FB hFB FD hFD p q)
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
    (Term.reindex (square E D f m FA hFA FE hFE FB hFB FD hFD p q)
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (sigmaSnd (B := reindex D (liftSub B (projection (interval Γ))))
      (afterBody E D f m FB hFB FD hFD p q)) :=
  Term.sigmaSndOver_reindex (X := reindex B (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true))
    (afterBody E D f m FB hFB FD hFD p q) (RelativeComparison.squareBody_one _)

end SquareKit.Cubical.Cartesian.DependentMappedPasting

namespace SquareKit.Cubical.Cartesian.DependentMappedPasting.Sections
open CategoryTheory DependentPasting
universe u
private theorem convert_symm {Ξ : Context.{u}} {X Y : Family Ξ} (h : X = Y) (t : Term X) :
    Term.convert h.symm (Term.convert h t) = t := by cases h; rfl

variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    {a b : Term A} (p : Term (homogeneousPath A a b))
    (x : Term (fiber E a)) (y : Term (fiber E b)) (P : Term (line E p))
    (P₀ : (Term.reindex P (endpointSub Γ false)) = (Term.convert (line_zero E p).symm x))
    (P₁ : (Term.convert (line_one E p) ((Term.reindex P (endpointSub Γ true)))) = y)

def fiberMap (a : Term A) : fiber E a ⟶ fiber D (Term.map f a) :=
  Functor.whiskerLeft (pair (𝟙 Γ) a).mapElements m

def sectionMap : line E p ⟶ line D (homogeneousPathMap f p) :=
  Functor.whiskerLeft (pair (projection (interval Γ)) (pathApp p)).mapElements m

private theorem map_reindex_convert {Ξ Ω : Context.{u}} {X Y : Family Ξ}
    (e : X ⟶ Y) {s t : Ω ⟶ Ξ} (h : s = t) (v : Term (reindex X s)) :
    Term.map (Functor.whiskerLeft t.mapElements e) ((Term.convert (congrArg (reindex X) h) v)) =
    (Term.convert (congrArg (reindex Y) h) (Term.map (Functor.whiskerLeft s.mapElements e) v)) := by
  cases h
  rfl

theorem sectionMap_zero :
    Term.map (fiberMap E D f m a) ((Term.convert (line_zero E p) ((Term.reindex P (endpointSub Γ false))))) =
    (Term.convert (line_zero D (homogeneousPathMap f p)) ((Term.reindex (Term.map (sectionMap E D f m p) P) (endpointSub Γ false)))) := by
  have h : endpointSub Γ false ≫ pair (projection (interval Γ)) (pathApp p) = pair (𝟙 Γ) a := by
    exact congrArg (pair (𝟙 Γ)) (pathApp_zero p)
  exact map_reindex_convert m h ((Term.reindex P (endpointSub Γ false)))

theorem sectionMap_one :
    Term.map (fiberMap E D f m b) ((Term.convert (line_one E p) ((Term.reindex P (endpointSub Γ true))))) =
    (Term.convert (line_one D (homogeneousPathMap f p)) ((Term.reindex (Term.map (sectionMap E D f m p) P) (endpointSub Γ true)))) := by
  have h : endpointSub Γ true ≫ pair (projection (interval Γ)) (pathApp p) = pair (𝟙 Γ) b := by
    exact congrArg (pair (𝟙 Γ)) (pathApp_one p)
  exact map_reindex_convert m h ((Term.reindex P (endpointSub Γ true)))

include P₀ in
theorem mapped_zero : (Term.reindex (Term.map (sectionMap E D f m p) P) (endpointSub Γ false)) =
    (Term.convert (line_zero D (homogeneousPathMap f p)).symm (Term.map (fiberMap E D f m a) x)) := by
  have hp : (Term.convert (line_zero E p) ((Term.reindex P (endpointSub Γ false)))) = x :=
    (congrArg (Term.convert (line_zero E p)) P₀).trans
      (convert_symm (line_zero E p).symm x)
  have h := (sectionMap_zero E D f m p P).symm.trans
    (congrArg (Term.map (fiberMap E D f m a)) hp)
  exact (convert_symm (line_zero D (homogeneousPathMap f p)) _).symm.trans
    (congrArg (Term.convert (line_zero D (homogeneousPathMap f p)).symm) h)

include P₁ in
theorem mapped_one : (Term.convert (line_one D (homogeneousPathMap f p)) ((Term.reindex (Term.map (sectionMap E D f m p) P) (endpointSub Γ true)))) = Term.map (fiberMap E D f m b) y :=
  (sectionMap_one E D f m p P).symm.trans (congrArg (Term.map (fiberMap E D f m b)) P₁)

theorem map_totalPath : homogeneousPathMap (totalMap E D f m) (totalPath E p x y P P₀ P₁) =
    totalPath D (homogeneousPathMap f p)
      (Term.map (fiberMap E D f m a) x) (Term.map (fiberMap E D f m b) y)
      (Term.map (sectionMap E D f m p) P)
      (mapped_zero E D f m p x P P₀) (mapped_one E D f m p y P P₁) := by
  apply pathApp_injective
  rfl

end SquareKit.Cubical.Cartesian.DependentMappedPasting.Sections

namespace SquareKit.Cubical.Cartesian.DependentMappedPasting.Sections
open CategoryTheory DependentPasting
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
    (E : Family (total A)) (D : Family (total B)) (f : A ⟶ B)
    (m : E ⟶ reindex D (PiDomain.baseMap f))
    (FA : Filling A) (hFA : FA.Lawful) (FE : Filling E) (hFE : FE.Lawful)
    (FB : Filling B) (hFB : FB.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber E a)) (y : Term (fiber E b)) (z : Term (fiber E c))
    (P : Term (line E p)) (Q : Term (line E q))
    (P₀ : (Term.reindex P (endpointSub Γ false)) = (Term.convert (line_zero E p).symm x))
    (P₁ : (Term.convert (line_one E p) ((Term.reindex P (endpointSub Γ true)))) = y)
    (Q₀ : (Term.reindex Q (endpointSub Γ false)) = (Term.convert (line_zero E q).symm y))
    (Q₁ : (Term.convert (line_one E q) ((Term.reindex Q (endpointSub Γ true)))) = z)

private theorem total_composite_body {Ξ : Context.{u}} {X : Family Ξ}
    (K : Filling X) (hK : K.Lawful) (Y : Family (total X)) (L : Filling Y) (hL : L.Lawful)
    {a b c : Term X} (p : Term (homogeneousPath X a b)) (q : Term (homogeneousPath X b c))
    (x : Term (fiber Y a)) (y : Term (fiber Y b)) (z : Term (fiber Y c))
    (P : Term (line Y p)) (Q : Term (line Y q))
    (P₀ : Term.reindex P (endpointSub Ξ false) = Term.convert (line_zero Y p).symm x)
    (P₁ : Term.convert (line_one Y p) (Term.reindex P (endpointSub Ξ true)) = y)
    (Q₀ : Term.reindex Q (endpointSub Ξ false) = Term.convert (line_zero Y q).symm y)
    (Q₁ : Term.convert (line_one Y q) (Term.reindex Q (endpointSub Ξ true)) = z) :
    pathApp (homogeneousConcat (sigmaFilling K hK L) (sigmaFilling_lawful K hK L hL)
      (totalPath Y p x y P P₀ P₁) (totalPath Y q y z Q Q₀ Q₁)) =
    totalBody Y (homogeneousConcat K hK p q) (composite K hK Y L p q x y P Q P₀ P₁ Q₀) :=
  congrArg pathApp (total_composite K hK Y L hL p q x y z P Q P₀ P₁ Q₀ Q₁)

noncomputable def before := Term.map (sectionMap E D f m (homogeneousConcat FA hFA p q))
  (composite FA hFA E FE p q x y P Q P₀ P₁ Q₀)
noncomputable def after := composite FB hFB D FD (homogeneousPathMap f p) (homogeneousPathMap f q)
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
      (before E D f m FA hFA FE p q x y P Q P₀ P₁ Q₀) := by
  have h := congrArg (Term.map (Functor.whiskerLeft (projection (interval Γ)).mapElements
    (totalMap E D f m))) (total_composite_body FA hFA E FE hFE p q x y z P Q P₀ P₁ Q₀ Q₁)
  exact h.trans (map_totalBody E D f m (homogeneousConcat FA hFA p q)
    (composite FA hFA E FE p q x y P Q P₀ P₁ Q₀))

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
      (after E D f m FB hFB FD p q x y P Q P₀ P₁ Q₀) := by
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
    RelativeComparison.squareBody (PathMapCoherence.concat FA hFA FB hFB f p q) := by
  unfold baseSquare
  rw [totalPath_first, totalPath_first]
  rfl

theorem first : RelativeComparison.squareBody (PathMapCoherence.concat FA hFA FB hFB f p q) =
    sigmaFst (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁)) :=
  (base_eq E f FA hFA FB hFB p q x y z P Q P₀ P₁ Q₀ Q₁).symm.trans
    (DependentMappedPasting.first E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))

noncomputable def cell : Term (reindex
    (reindex D (liftSub B (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (pair (𝟙 _) (RelativeComparison.squareBody (PathMapCoherence.concat FA hFA FB hFB f p q)))) :=
  Term.sigmaSndOver (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
    (RelativeComparison.squareBody (PathMapCoherence.concat FA hFA FB hFB f p q))
    (first E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem cell_face {Δ : Context.{u}}
    (σ : Δ ⟶ total (interval (total (interval Γ))))
    (v : Term (reindex B (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (V : Term (reindex D (pair (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ)) v)))
    (hv : Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁)) σ =
      sigmaIntro (B := reindex D (liftSub B
        (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) v V) :
    HEq ((Term.reindex (cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁) σ)) V :=
  Term.sigmaSndOver_reindex
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
    (RelativeComparison.squareBody (PathMapCoherence.concat FA hFA FB hFB f p q))
    (first E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)
    σ (sigmaIntro v V) hv

theorem cell_top_face (ε : Bool)
    (v : Term (homogeneousPath B (Term.map f a) (Term.map f c))) (V : Term (line D v))
    (hv : Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
      (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) = totalBody D v V) :
    HEq ((Term.reindex (cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁) (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)))) V :=
  cell_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁
    (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) (pathApp v) V hv

theorem total_zero : Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
    (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    totalBody D (homogeneousPathMap f (homogeneousConcat FA hFA p q)) (before E D f m FA hFA FE p q x y P Q P₀ P₁ Q₀) :=
  (RelativeComparison.squareBody_zero _).trans
    (before_body E D f m FA hFA FE hFE p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem cell_zero : HEq
    ((Term.reindex (cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁) (liftSub (interval (total (interval Γ))) (endpointSub Γ false))))
    (before E D f m FA hFA FE p q x y P Q P₀ P₁ Q₀) :=
  cell_top_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁ false
    (homogeneousPathMap f (homogeneousConcat FA hFA p q)) (before E D f m FA hFA FE p q x y P Q P₀ P₁ Q₀)
    (total_zero E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem total_one : Term.reindex (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD
    (totalPath E p x y P P₀ P₁) (totalPath E q y z Q Q₀ Q₁))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    totalBody D (homogeneousConcat FB hFB (homogeneousPathMap f p) (homogeneousPathMap f q)) (after E D f m FB hFB FD p q x y P Q P₀ P₁ Q₀) :=
  (RelativeComparison.squareBody_one _).trans
    (after_body E D f m FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem cell_one : HEq
    ((Term.reindex (cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁) (liftSub (interval (total (interval Γ))) (endpointSub Γ true))))
    (after E D f m FB hFB FD p q x y P Q P₀ P₁ Q₀) :=
  cell_top_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁ true
    (homogeneousConcat FB hFB (homogeneousPathMap f p) (homogeneousPathMap f q)) (after E D f m FB hFB FD p q x y P Q P₀ P₁ Q₀)
    (total_one E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁)

theorem cell_left : HEq
    ((Term.reindex (cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁) (endpointSub (total (interval Γ)) false)))
    ((Term.reindex (Term.map (fiberMap E D f m a) x) (projection (interval Γ)))) :=
  cell_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁
    (endpointSub (total (interval Γ)) false) ((Term.reindex (Term.map f a) (projection (interval Γ))))
    ((Term.reindex (Term.map (fiberMap E D f m a) x) (projection (interval Γ))))
    (RelativeComparison.squareBody_start _)

theorem cell_right : HEq
    ((Term.reindex (cell E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁) (endpointSub (total (interval Γ)) true)))
    ((Term.reindex (Term.map (fiberMap E D f m c) z) (projection (interval Γ)))) :=
  cell_face E D f m FA hFA FE hFE FB hFB FD hFD p q x y z P Q P₀ P₁ Q₀ Q₁
    (endpointSub (total (interval Γ)) true) ((Term.reindex (Term.map f c) (projection (interval Γ))))
    ((Term.reindex (Term.map (fiberMap E D f m c) z) (projection (interval Γ))))
    (RelativeComparison.squareBody_finish _)

end SquareKit.Cubical.Cartesian.DependentMappedPasting.Sections

namespace SquareKit.Cubical.Cartesian.DependentMappedPasting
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
      (intervalSub (intervalSub σ)) := by
  have hn := PathMapCoherence.concatSquareRaw_reindex
    (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
    (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD)
    (totalMap E D f m) p q σ
  have hl := PathMapCoherence.concat_square_raw
    (sigmaFilling (FA.reindex σ) (hFA.reindex σ) (FE.reindex (liftSub A σ)))
    (sigmaFilling_lawful (FA.reindex σ) (hFA.reindex σ) (FE.reindex (liftSub A σ)) (hFE.reindex _))
    (sigmaFilling (FB.reindex σ) (hFB.reindex σ) (FD.reindex (liftSub B σ)))
    (sigmaFilling_lawful (FB.reindex σ) (hFB.reindex σ) (FD.reindex (liftSub B σ)) (hFD.reindex _))
    (totalMap (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
      (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m))
    (homogeneousReindex p σ) (homogeneousReindex q σ)
  have hr := congrArg (fun t => Term.reindex t (intervalSub (intervalSub σ)))
    (PathMapCoherence.concat_square_raw
      (sigmaFilling FA hFA FE) (sigmaFilling_lawful FA hFA FE hFE)
      (sigmaFilling FB hFB FD) (sigmaFilling_lawful FB hFB FD hFD)
      (totalMap E D f m) p q)
  exact hl.trans (hn.trans hr.symm)
theorem baseSquare_reindex :
    baseSquare (reindex E (liftSub A σ)) (Functor.whiskerLeft σ.mapElements f)
      (FA.reindex σ) (hFA.reindex σ) (FB.reindex σ) (hFB.reindex σ)
      (homogeneousReindex p σ) (homogeneousReindex q σ) =
    Term.reindex (baseSquare E f FA hFA FB hFB p q) (intervalSub (intervalSub σ)) :=
  PathMapCoherence.concatSquareRaw_reindex FA hFA FB hFB f
    (homogeneousPathMap (PropositionExtension.first E) p)
    (homogeneousPathMap (PropositionExtension.first E) q) σ

private theorem sndOver_heq {Ξ : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (s : Term (sigma X Y)) (t : Term X) (h : t = sigmaFst s) :
    HEq (Term.sigmaSndOver s t h) (sigmaSnd s) := by
  cases h
  rfl

theorem square_reindex : HEq
    (Term.reindex (square E D f m FA hFA FE hFE FB hFB FD hFD p q)
      (intervalSub (intervalSub σ)))
    (square (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
      (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
      (FA.reindex σ) (hFA.reindex σ) (FE.reindex (liftSub A σ)) (hFE.reindex _)
      (FB.reindex σ) (hFB.reindex σ) (FD.reindex (liftSub B σ)) (hFD.reindex _)
      (homogeneousReindex p σ) (homogeneousReindex q σ)) := by
  have hn := totalSquare_reindex E D f m FA hFA FE hFE FB hFB FD hFD p q σ
  have h := Term.sigmaSndOver_reindex
    (totalSquare E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (baseSquare E f FA hFA FB hFB p q) (first E D f m FA hFA FE hFE FB hFB FD hFD p q)
    (intervalSub (intervalSub σ)) _ hn.symm
  exact h.trans (sndOver_heq _ _
    (first (reindex E (liftSub A σ)) (reindex D (liftSub B σ))
      (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft (liftSub A σ).mapElements m)
      (FA.reindex σ) (hFA.reindex σ) (FE.reindex (liftSub A σ)) (hFE.reindex _)
      (FB.reindex σ) (hFB.reindex σ) (FD.reindex (liftSub B σ)) (hFD.reindex _)
      (homogeneousReindex p σ) (homogeneousReindex q σ))).symm

end SquareKit.Cubical.Cartesian.DependentMappedPasting
