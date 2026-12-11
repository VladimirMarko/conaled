import SquareKit.Internal.Cubical.DependentTransportComposition
import SquareKit.Internal.Cubical.RelativeFillingComparison
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.DependentPasting
open CategoryTheory NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (B : Family (total A)) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber B a)) (y : Term (fiber B b)) (z : Term (fiber B c))
    (P : Term (line B p)) (Q : Term (line B q))
    (P₀ : P.reindex (endpointSub Γ false) = x.convert (line_zero B p).symm)
    (P₁ : (P.reindex (endpointSub Γ true)).convert (line_one B p) = y)
    (Q₀ : Q.reindex (endpointSub Γ false) = y.convert (line_zero B q).symm)
    (Q₁ : (Q.reindex (endpointSub Γ true)).convert (line_one B q) = z)

private theorem convert_reindex_heq {Ξ Ω : Context.{u}} {C D : Family Ξ}
    (h : C = D) (t : Term C) (σ : Ω ⟶ Ξ) : HEq ((t.convert h).reindex σ) (t.reindex σ) := by
  cases h
  rfl

noncomputable def right := Q.convert (squareFamily_right F hF B p q).symm
noncomputable def bottom := P.convert (squareFamily_zero F hF B p q).symm

include P₀ in
theorem bottom_zero : (bottom F hF B p q P).reindex (endpointSub Γ false) =
    (concatLeft F hF B p q x).reindex (endpointSub Γ false) := by
  apply eq_of_heq
  exact (convert_reindex_heq _ _ _).trans ((heq_of_eq P₀).trans
    ((Term.convert_heq _ _).trans (convert_reindex_heq
      (squareFamily_left F hF B p q).symm (x.reindex (projection (interval Γ)))
      (endpointSub Γ false)).symm))

include P₁ Q₀ in
theorem bottom_one : (bottom F hF B p q P).reindex (endpointSub Γ true) =
    (right F hF B p q Q).reindex (endpointSub Γ false) := by
  apply eq_of_heq
  exact (convert_reindex_heq _ _ _).trans
    ((Term.convert_heq (line_one B p) _).symm.trans ((heq_of_eq P₁).trans
      ((Term.convert_heq _ _).symm.trans ((heq_of_eq Q₀).symm.trans
        (convert_reindex_heq _ _ _).symm))))

noncomputable def initial : Term (reindex
    (path (squareFamily F hF B p q) (concatLeft F hF B p q x) (right F hF B p q Q))
    (endpointSub Γ false)) :=
  Term.map (pathReindexIso (squareFamily F hF B p q)
    (concatLeft F hF B p q x) (right F hF B p q Q) (endpointSub Γ false)).inv
    (pathLam (bottom F hF B p q P)
      (bottom_zero F hF B p q x P P₀) (bottom_one F hF B p q y P Q P₁ Q₀))

/-- Compose arbitrary dependent sections over the selected native base square. -/
noncomputable def composite : Term (line B (homogeneousConcat F hF p q)) :=
  (pathApp (squareTop (G.reindex (squareMap F hF p q)) (hG.reindex _)
    (concatLeft F hF B p q x) (right F hF B p q Q)
    (initial F hF B p q x y P Q P₀ P₁ Q₀))).convert (squareFamily_one F hF B p q)

theorem composite_zero :
    (composite F hF B G hG p q x y P Q P₀ P₁ Q₀).reindex (endpointSub Γ false) =
      x.convert (line_zero B (homogeneousConcat F hF p q)).symm := by
  apply eq_of_heq
  exact (convert_reindex_heq _ _ _).trans
    ((heq_of_eq (pathApp_zero (squareTop (G.reindex (squareMap F hF p q)) (hG.reindex _)
      (concatLeft F hF B p q x) (right F hF B p q Q)
      (initial F hF B p q x y P Q P₀ P₁ Q₀)))).trans
      ((convert_reindex_heq (squareFamily_left F hF B p q).symm
        (x.reindex (projection (interval Γ))) (endpointSub Γ true)).trans
        (Term.convert_heq _ x).symm))

include Q₁ in
theorem composite_one :
    ((composite F hF B G hG p q x y P Q P₀ P₁ Q₀).reindex (endpointSub Γ true)).convert
      (line_one B (homogeneousConcat F hF p q)) = z := by
  apply eq_of_heq
  exact (Term.convert_heq _ _).trans ((convert_reindex_heq _ _ _).trans
    ((heq_of_eq (pathApp_one (squareTop (G.reindex (squareMap F hF p q)) (hG.reindex _)
      (concatLeft F hF B p q x) (right F hF B p q Q)
      (initial F hF B p q x y P Q P₀ P₁ Q₀)))).trans
      ((convert_reindex_heq (squareFamily_right F hF B p q).symm Q
        (endpointSub Γ true)).trans
        ((Term.convert_heq (line_one B q) _).symm.trans (heq_of_eq Q₁)))))

end SquareKit.Cubical.Presheaf.DependentPasting

namespace SquareKit.Cubical.Presheaf.DependentPasting
open CategoryTheory NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (B : Family (total A)) (G H : Filling B) (hG : G.Lawful) (hH : H.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber B a)) (y : Term (fiber B b))
    (P : Term (line B p)) (Q : Term (line B q))
    (P₀ : P.reindex (endpointSub Γ false) = x.convert (line_zero B p).symm)
    (P₁ : (P.reindex (endpointSub Γ true)).convert (line_one B p) = y)
    (Q₀ : Q.reindex (endpointSub Γ false) = y.convert (line_zero B q).symm)

noncomputable def independentSquare :=
  RelativeFillingComparison.fillers
    (pathFilling (G.reindex (squareMap F hF p q)) (hG.reindex _)
      (concatLeft F hF B p q x) (right F hF B p q Q))
    (pathFilling (H.reindex (squareMap F hF p q)) (hH.reindex _)
      (concatLeft F hF B p q x) (right F hF B p q Q))
    (pathFilling_lawful _ _ _ _) (pathFilling_lawful _ _ _ _)
    (𝟙 _) (Cofibration.bot Γ)
    (OpenBox.empty _ (initial F hF B p q x y P Q P₀ P₁ Q₀))

noncomputable def independentTop :=
  homogeneousPathMap (pathReindexIso (squareFamily F hF B p q)
    (concatLeft F hF B p q x) (right F hF B p q Q) (endpointSub Γ true)).hom
    (homogeneousReindex (independentSquare F hF B G H hG hH p q x y P Q P₀ P₁ Q₀)
      (endpointSub Γ true))

theorem independentTop_zero :
    (pathApp (independentTop F hF B G H hG hH p q x y P Q P₀ P₁ Q₀)).reindex
      (endpointSub Γ false) =
    squareTop (G.reindex (squareMap F hF p q)) (hG.reindex _)
      (concatLeft F hF B p q x) (right F hF B p q Q)
      (initial F hF B p q x y P Q P₀ P₁ Q₀) :=
  pathApp_zero _

theorem independentTop_one :
    (pathApp (independentTop F hF B G H hG hH p q x y P Q P₀ P₁ Q₀)).reindex
      (endpointSub Γ true) =
    squareTop (H.reindex (squareMap F hF p q)) (hH.reindex _)
      (concatLeft F hF B p q x) (right F hF B p q Q)
      (initial F hF B p q x y P Q P₀ P₁ Q₀) :=
  pathApp_one _

end SquareKit.Cubical.Presheaf.DependentPasting

namespace SquareKit.Cubical.Presheaf.DependentPasting
open CategoryTheory NativeTransportComposition
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (B : Family (total A)) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber B a)) (y : Term (fiber B b))
    (P : Term (line B p)) (Q : Term (line B q))
    (P₀ : P.reindex (endpointSub Γ false) = x.convert (line_zero B p).symm)
    (P₁ : (P.reindex (endpointSub Γ true)).convert (line_one B p) = y)
    (Q₀ : Q.reindex (endpointSub Γ false) = y.convert (line_zero B q).symm)
    {Δ : Context.{u}} (σ : Δ ⟶ Γ)

private theorem filling_reindex_heq {Ξ Ω : Context.{u}} {C : Family Ξ}
    (H : Filling C) {s t : Ω ⟶ Ξ} (h : s = t) : HEq (H.reindex s) (H.reindex t) := by
  cases h
  rfl

private theorem composite_reindex_of_boundaries
    (P₀' : (P.reindex (liftSub (interval Γ) σ)).reindex (endpointSub Δ false) =
      (x.reindex σ).convert
        (line_zero (reindex B (liftSub A σ)) (homogeneousReindex p σ)).symm)
    (P₁' : ((P.reindex (liftSub (interval Γ) σ)).reindex (endpointSub Δ true)).convert
      (line_one (reindex B (liftSub A σ)) (homogeneousReindex p σ)) = y.reindex σ)
    (Q₀' : (Q.reindex (liftSub (interval Γ) σ)).reindex (endpointSub Δ false) =
      (y.reindex σ).convert
        (line_zero (reindex B (liftSub A σ)) (homogeneousReindex q σ)).symm) : HEq
    (composite (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
      (G.reindex (liftSub A σ)) (hG.reindex _) (homogeneousReindex p σ) (homogeneousReindex q σ)
      (x.reindex σ) (y.reindex σ) (P.reindex (liftSub (interval Γ) σ))
      (Q.reindex (liftSub (interval Γ) σ)) P₀' P₁' Q₀')
    ((composite F hF B G hG p q x y P Q P₀ P₁ Q₀).reindex (liftSub (interval Γ) σ)) := by
  let L := liftSub (interval Γ) σ
  let LL := liftSub (interval (total (interval Γ))) L
  let S := squareMap F hF p q
  let S' := squareMap (F.reindex σ) (hF.reindex _) (homogeneousReindex p σ) (homogeneousReindex q σ)
  let l := concatLeft F hF B p q x
  let r := right F hF B p q Q
  let z := bottom F hF B p q P
  let l' := concatLeft (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (x.reindex σ)
  let r' := right (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (Q.reindex L)
  let z' := bottom (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (P.reindex L)
  have h₀ := bottom_zero F hF B p q x P P₀
  have h₁ := bottom_one F hF B p q y P Q P₁ Q₀
  have h₀' := bottom_zero (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (x.reindex σ) (P.reindex L) P₀'
  have h₁' := bottom_one (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (y.reindex σ) (P.reindex L)
    (Q.reindex L) P₁' Q₀'
  have hr : HEq r' (r.reindex L) :=
    (Term.convert_heq _ _).trans (convert_reindex_heq _ _ _).symm
  have hz : HEq z' (z.reindex L) :=
    (Term.convert_heq _ _).trans (convert_reindex_heq _ _ _).symm
  have hs := squareMap_reindex F hF p q σ
  have hn := squareTopOfSection_body_reindex (G.reindex S) (hG.reindex _) l r z h₀ h₁ σ
  have hc := squareTopOfSection_body_heq
    ((G.reindex (liftSub A σ)).reindex S') ((hG.reindex _).reindex _) l' r' z' h₀' h₁'
    ((G.reindex S).reindex LL) ((hG.reindex _).reindex _)
    (l.reindex L) (r.reindex L) (z.reindex L)
    (congrArg (fun t => t.reindex σ) h₀) (congrArg (fun t => t.reindex σ) h₁)
    (congrArg (fun t => reindex B t) hs.symm) (filling_reindex_heq G hs.symm)
    (concatLeft_reindex F hF B p q σ x) hr hz
  exact (Term.convert_heq _ _).trans (hc.trans
    ((heq_of_eq hn).trans (convert_reindex_heq _ _ _).symm))

theorem composite_reindex : HEq
    (composite (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
      (G.reindex (liftSub A σ)) (hG.reindex _) (homogeneousReindex p σ) (homogeneousReindex q σ)
      (x.reindex σ) (y.reindex σ) (P.reindex (liftSub (interval Γ) σ))
      (Q.reindex (liftSub (interval Γ) σ))
      ((congrArg (fun t => t.reindex σ) P₀).trans (Term.convert_reindex _ _ _))
      ((Term.convert_reindex _ _ _).symm.trans (congrArg (fun t => t.reindex σ) P₁))
      ((congrArg (fun t => t.reindex σ) Q₀).trans (Term.convert_reindex _ _ _)))
    ((composite F hF B G hG p q x y P Q P₀ P₁ Q₀).reindex (liftSub (interval Γ) σ)) :=
  composite_reindex_of_boundaries F hF B G hG p q x y P Q P₀ P₁ Q₀ σ _ _ _

noncomputable def rebuiltTop (H : Filling (reindex B (liftSub A σ))) (hH : H.Lawful) :=
  independentTop (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (G.reindex (liftSub A σ)) H (hG.reindex _) hH
    (homogeneousReindex p σ) (homogeneousReindex q σ)
    (x.reindex σ) (y.reindex σ) (P.reindex (liftSub (interval Γ) σ))
    (Q.reindex (liftSub (interval Γ) σ))
    ((congrArg (fun t => t.reindex σ) P₀).trans (Term.convert_reindex _ _ _))
    ((Term.convert_reindex _ _ _).symm.trans (congrArg (fun t => t.reindex σ) P₁))
    ((congrArg (fun t => t.reindex σ) Q₀).trans (Term.convert_reindex _ _ _))

theorem rebuiltTop_source (H : Filling (reindex B (liftSub A σ))) (hH : H.Lawful) : HEq
    (pathApp ((pathApp (rebuiltTop F hF B G hG p q x y P Q P₀ P₁ Q₀ σ H hH)).reindex
      (endpointSub Δ false)))
    ((composite F hF B G hG p q x y P Q P₀ P₁ Q₀).reindex (liftSub (interval Γ) σ)) := by
  have e := independentTop_zero (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (G.reindex (liftSub A σ)) H (hG.reindex _) hH
    (homogeneousReindex p σ) (homogeneousReindex q σ)
    (x.reindex σ) (y.reindex σ) (P.reindex (liftSub (interval Γ) σ))
    (Q.reindex (liftSub (interval Γ) σ))
    ((congrArg (fun t => t.reindex σ) P₀).trans (Term.convert_reindex _ _ _))
    ((Term.convert_reindex _ _ _).symm.trans (congrArg (fun t => t.reindex σ) P₁))
    ((congrArg (fun t => t.reindex σ) Q₀).trans (Term.convert_reindex _ _ _))
  exact (heq_of_eq (congrArg pathApp e)).trans ((Term.convert_heq _ _).symm.trans
    (composite_reindex F hF B G hG p q x y P Q P₀ P₁ Q₀ σ))

theorem rebuiltTop_target (H : Filling (reindex B (liftSub A σ))) (hH : H.Lawful) : HEq
    (pathApp ((pathApp (rebuiltTop F hF B G hG p q x y P Q P₀ P₁ Q₀ σ H hH)).reindex
      (endpointSub Δ true)))
    (composite (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ)) H hH
      (homogeneousReindex p σ) (homogeneousReindex q σ) (x.reindex σ) (y.reindex σ)
      (P.reindex (liftSub (interval Γ) σ)) (Q.reindex (liftSub (interval Γ) σ))
      ((congrArg (fun t => t.reindex σ) P₀).trans (Term.convert_reindex _ _ _))
      ((Term.convert_reindex _ _ _).symm.trans (congrArg (fun t => t.reindex σ) P₁))
      ((congrArg (fun t => t.reindex σ) Q₀).trans (Term.convert_reindex _ _ _))) := by
  have e := independentTop_one (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (G.reindex (liftSub A σ)) H (hG.reindex _) hH
    (homogeneousReindex p σ) (homogeneousReindex q σ)
    (x.reindex σ) (y.reindex σ) (P.reindex (liftSub (interval Γ) σ))
    (Q.reindex (liftSub (interval Γ) σ))
    ((congrArg (fun t => t.reindex σ) P₀).trans (Term.convert_reindex _ _ _))
    ((Term.convert_reindex _ _ _).symm.trans (congrArg (fun t => t.reindex σ) P₁))
    ((congrArg (fun t => t.reindex σ) Q₀).trans (Term.convert_reindex _ _ _))
  exact (heq_of_eq (congrArg pathApp e)).trans (Term.convert_heq _ _).symm

end SquareKit.Cubical.Presheaf.DependentPasting
