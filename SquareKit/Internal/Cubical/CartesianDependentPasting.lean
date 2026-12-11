import SquareKit.Internal.Cubical.CartesianTransportConcatenation
import SquareKit.Internal.Cubical.CartesianRelativeFillingComparison
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.DependentPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (B : Family (total A)) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
def fiber (a : Term A) : Family Γ := reindex B (pair (𝟙 Γ) a)
def line : Family (total (interval Γ)) := reindex B (pair (projection (interval Γ)) (pathApp p))
theorem line_zero : reindex (line B p) (endpointSub Γ false) = fiber B a :=
  congrArg (fiber B) (pathApp_zero p)
theorem line_one : reindex (line B p) (endpointSub Γ true) = fiber B b :=
  congrArg (fiber B) (pathApp_one p)

noncomputable def square := NativeSquare.fill F false
  (Term.reindex a (projection (interval Γ))) (pathApp q) (pathApp p)
  (pathApp_zero p) ((pathApp_one p).trans (pathApp_zero q).symm)
noncomputable def squareMap : total (interval (total (interval Γ))) ⟶ total A :=
  pair (NativeSquare.squareBase Γ) (square F p q)
noncomputable abbrev squareFamily := reindex B (squareMap F p q)
include hF in
theorem squareFamily_left :
    reindex (squareFamily F B p q) (DependentSquare.side false) =
      reindex (fiber B a) (projection (interval Γ)) :=
  congrArg (fun t => reindex B (pair (projection (interval Γ)) t))
    (NativeSquare.fill_left F hF false _ _ _ _ _)
include hF in
theorem squareFamily_right :
    reindex (squareFamily F B p q) (DependentSquare.side true) = line B q :=
  congrArg (fun t => reindex B (pair (projection (interval Γ)) t))
    (NativeSquare.fill_right F hF false _ _ _ _ _)
include hF in
theorem squareFamily_zero :
    reindex (squareFamily F B p q) (endpointSub (total (interval Γ)) false) = line B p :=
  congrArg (fun t => reindex B (pair (projection (interval Γ)) t))
    (NativeSquare.fill_source F hF false _ _ _ _ _)
theorem squareFamily_one :
    reindex (squareFamily F B p q) (endpointSub (total (interval Γ)) true) =
      line B (homogeneousConcat F hF p q) := rfl

variable (x : Term (fiber B a)) (y : Term (fiber B b)) (z : Term (fiber B c))
    (P : Term (line B p)) (Q : Term (line B q))
    (P₀ : Term.reindex P (endpointSub Γ false) = Term.convert (line_zero B p).symm x)
    (P₁ : Term.convert (line_one B p) (Term.reindex P (endpointSub Γ true)) = y)
    (Q₀ : Term.reindex Q (endpointSub Γ false) = Term.convert (line_zero B q).symm y)
    (Q₁ : Term.convert (line_one B q) (Term.reindex Q (endpointSub Γ true)) = z)

private theorem convert_heq {Ξ : Context.{u}} {C D : Family Ξ}
    (h : C = D) (t : Term C) : HEq (Term.convert h t) t := by cases h; rfl
private theorem convert_reindex_heq {Ξ Ω : Context.{u}} {C D : Family Ξ}
    (h : C = D) (t : Term C) (σ : Ω ⟶ Ξ) :
    HEq (Term.reindex (Term.convert h t) σ) (Term.reindex t σ) := by cases h; rfl

noncomputable def left := Term.convert (squareFamily_left F hF B p q).symm
  (Term.reindex x (projection (interval Γ)))
noncomputable def right := Term.convert (squareFamily_right F hF B p q).symm Q
noncomputable def bottom := Term.convert (squareFamily_zero F hF B p q).symm P

include P₀ in
theorem bottom_zero : Term.reindex (bottom F hF B p q P) (endpointSub Γ false) =
    Term.reindex (left F hF B p q x) (endpointSub Γ false) := by
  apply eq_of_heq
  exact (convert_reindex_heq _ _ _).trans ((heq_of_eq P₀).trans
    ((convert_heq _ _).trans (convert_reindex_heq
      (squareFamily_left F hF B p q).symm (Term.reindex x (projection (interval Γ)))
      (endpointSub Γ false)).symm))

include P₁ Q₀ in
theorem bottom_one : Term.reindex (bottom F hF B p q P) (endpointSub Γ true) =
    Term.reindex (right F hF B p q Q) (endpointSub Γ false) := by
  apply eq_of_heq
  exact (convert_reindex_heq _ _ _).trans
    ((convert_heq (line_one B p) _).symm.trans ((heq_of_eq P₁).trans
      ((convert_heq _ _).symm.trans ((heq_of_eq Q₀).symm.trans
        (convert_reindex_heq _ _ _).symm))))

noncomputable def filled := DependentSquare.fill (squareFamily F B p q)
  (G.reindex (squareMap F p q))
  (left F hF B p q x) (right F hF B p q Q) (bottom F hF B p q P)
  (bottom_zero F hF B p q x P P₀) (bottom_one F hF B p q y P Q P₁ Q₀)

noncomputable def composite : Term (line B (homogeneousConcat F hF p q)) :=
  Term.convert (squareFamily_one F hF B p q)
    (Term.reindex (filled F hF B G p q x y P Q P₀ P₁ Q₀)
      (endpointSub (total (interval Γ)) true))

include hG in
theorem filled_source : Term.reindex (filled F hF B G p q x y P Q P₀ P₁ Q₀)
    (endpointSub (total (interval Γ)) false) = bottom F hF B p q P :=
  DependentSquare.fill_source _ _ (hG.reindex _) _ _ _ _ _
include hG in
theorem filled_left : Term.reindex (filled F hF B G p q x y P Q P₀ P₁ Q₀)
    (DependentSquare.side false) = left F hF B p q x :=
  DependentSquare.fill_left _ _ (hG.reindex _) _ _ _ _ _
include hG in
theorem filled_right : Term.reindex (filled F hF B G p q x y P Q P₀ P₁ Q₀)
    (DependentSquare.side true) = right F hF B p q Q :=
  DependentSquare.fill_right _ _ (hG.reindex _) _ _ _ _ _

include hG in
theorem composite_zero :
    Term.reindex (composite F hF B G p q x y P Q P₀ P₁ Q₀) (endpointSub Γ false) =
      Term.convert (line_zero B (homogeneousConcat F hF p q)).symm x := by
  apply eq_of_heq
  have e := congrArg (fun t => Term.reindex t (endpointSub Γ true))
    (filled_left F hF B G hG p q x y P Q P₀ P₁ Q₀)
  exact (convert_reindex_heq _ _ _).trans ((heq_of_eq e).trans
    ((convert_reindex_heq (squareFamily_left F hF B p q).symm
      (Term.reindex x (projection (interval Γ))) (endpointSub Γ true)).trans
      (convert_heq _ x).symm))

include hG Q₁ in
theorem composite_one :
    Term.convert (line_one B (homogeneousConcat F hF p q))
      (Term.reindex (composite F hF B G p q x y P Q P₀ P₁ Q₀) (endpointSub Γ true)) = z := by
  apply eq_of_heq
  have e := congrArg (fun t => Term.reindex t (endpointSub Γ true))
    (filled_right F hF B G hG p q x y P Q P₀ P₁ Q₀)
  exact (convert_heq _ _).trans ((convert_reindex_heq _ _ _).trans
    ((heq_of_eq e).trans ((convert_reindex_heq (squareFamily_right F hF B p q).symm Q
      (endpointSub Γ true)).trans ((convert_heq (line_one B q) _).symm.trans
        (heq_of_eq Q₁)))))

noncomputable def independentSquare (H : Filling B) (hH : H.Lawful) :=
  RelativeFillingComparison.fillers (G.reindex (squareMap F p q)) (H.reindex (squareMap F p q))
    (hG.reindex _) (hH.reindex _) (𝟙 _) (DependentSquare.face (Γ := Γ))
    (endpoint (total (interval Γ)) false)
    (DependentSquare.box (squareFamily F B p q) (left F hF B p q x) (right F hF B p q Q)
      (bottom F hF B p q P) (bottom_zero F hF B p q x P P₀)
      (bottom_one F hF B p q y P Q P₁ Q₀))

noncomputable def independentTop (H : Filling B) (hH : H.Lawful) :
    Term (homogeneousPath (line B (homogeneousConcat F hF p q))
      (composite F hF B G p q x y P Q P₀ P₁ Q₀)
      (composite F hF B H p q x y P Q P₀ P₁ Q₀)) :=
  homogeneousReindex (independentSquare F hF B G hG p q x y P Q P₀ P₁ Q₀ H hH)
    (endpointSub (total (interval Γ)) true)

end SquareKit.Cubical.Cartesian.DependentPasting

namespace SquareKit.Cubical.Cartesian.DependentSquare
open CategoryTheory
universe u
variable {Γ : Context.{u}} (D : Family (total (interval (total (interval Γ)))))
    (F : Filling D) (hF : F.Lawful)
    (l : Term (reindex D (side false))) (r : Term (reindex D (side true)))
    (b : Term (reindex D (endpointSub (total (interval Γ)) false)))
    (h₀ : Term.reindex b (endpointSub Γ false) = Term.reindex l (endpointSub Γ false))
    (h₁ : Term.reindex b (endpointSub Γ true) = Term.reindex r (endpointSub Γ false))

include hF in
theorem fill_reindex {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    fill (reindex D (intervalSub (intervalSub σ))) (F.reindex (intervalSub (intervalSub σ)))
      (Term.reindex l (intervalSub σ)) (Term.reindex r (intervalSub σ))
      (Term.reindex b (intervalSub σ))
      (congrArg (fun t => Term.reindex t σ) h₀) (congrArg (fun t => Term.reindex t σ) h₁) =
    Term.reindex (fill D F l r b h₀ h₁) (intervalSub (intervalSub σ)) := by
  have hb : (box D l r b h₀ h₁).reindex (intervalSub σ) =
      box (reindex D (intervalSub (intervalSub σ)))
        (Term.reindex l (intervalSub σ)) (Term.reindex r (intervalSub σ))
        (Term.reindex b (intervalSub σ))
        (congrArg (fun t => Term.reindex t σ) h₀) (congrArg (fun t => Term.reindex t σ) h₁) := by
    apply OpenBox.ext
    · exact congrArg (fun s => s.reindex (swapIntervals Δ))
        (endpointBoundary_reindex (reindex D (swapIntervals Γ)) l r (intervalSub σ))
    · rfl
  exact (congrArg (F.fill (intervalSub (intervalSub σ)) (face (Γ := Δ))
    (endpoint (total (interval Δ)) false)) hb.symm).trans
    (hF.uniform (𝟙 _) (face (Γ := Γ)) (endpoint (total (interval Γ)) false)
      (box D l r b h₀ h₁) (intervalSub σ))

end SquareKit.Cubical.Cartesian.DependentSquare

namespace SquareKit.Cubical.Cartesian.DependentPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (B : Family (total A)) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber B a)) (y : Term (fiber B b))
    (P : Term (line B p)) (Q : Term (line B q))
    (P₀ : Term.reindex P (endpointSub Γ false) = Term.convert (line_zero B p).symm x)
    (P₁ : Term.convert (line_one B p) (Term.reindex P (endpointSub Γ true)) = y)
    (Q₀ : Term.reindex Q (endpointSub Γ false) = Term.convert (line_zero B q).symm y)
    {Δ : Context.{u}} (σ : Δ ⟶ Γ)

private theorem convert_reindex {Ξ Ω : Context.{u}} {C D : Family Ξ}
    (h : C = D) (t : Term C) (σ : Ω ⟶ Ξ) :
    Term.reindex (Term.convert h t) σ =
      Term.convert (congrArg (fun T => reindex T σ) h) (Term.reindex t σ) := by cases h; rfl
private theorem filling_reindex_heq {Ξ Ω : Context.{u}} {C : Family Ξ}
    (H : Filling C) {s t : Ω ⟶ Ξ} (h : s = t) : HEq (H.reindex s) (H.reindex t) := by cases h; rfl
private theorem term_reindex_heq {Ξ Ω : Context.{u}} {C D : Family Ξ}
    (e : C = D) {t : Term C} {s : Term D} (h : HEq t s) (σ : Ω ⟶ Ξ) :
    HEq (Term.reindex t σ) (Term.reindex s σ) := by
  cases e
  cases eq_of_heq h
  rfl
private theorem fill_heq {Ξ : Context.{u}} {D E : Family (total (interval (total (interval Ξ))))}
    (F : Filling D) (G : Filling E)
    (l : Term (reindex D (DependentSquare.side false))) (r : Term (reindex D (DependentSquare.side true)))
    (b : Term (reindex D (endpointSub (total (interval Ξ)) false)))
    (h₀ : Term.reindex b (endpointSub Ξ false) = Term.reindex l (endpointSub Ξ false))
    (h₁ : Term.reindex b (endpointSub Ξ true) = Term.reindex r (endpointSub Ξ false))
    (l' : Term (reindex E (DependentSquare.side false))) (r' : Term (reindex E (DependentSquare.side true)))
    (b' : Term (reindex E (endpointSub (total (interval Ξ)) false)))
    (h₀' : Term.reindex b' (endpointSub Ξ false) = Term.reindex l' (endpointSub Ξ false))
    (h₁' : Term.reindex b' (endpointSub Ξ true) = Term.reindex r' (endpointSub Ξ false))
    (e : D = E) (hF : HEq F G) (hl : HEq l l') (hr : HEq r r') (hb : HEq b b') :
    HEq (DependentSquare.fill D F l r b h₀ h₁) (DependentSquare.fill E G l' r' b' h₀' h₁') := by
  cases e
  cases eq_of_heq hF
  cases eq_of_heq hl
  cases eq_of_heq hr
  cases eq_of_heq hb
  rfl

include hF in
theorem squareMap_reindex :
    intervalSub (intervalSub σ) ≫ squareMap F p q =
      squareMap (F.reindex σ) (homogeneousReindex p σ) (homogeneousReindex q σ) ≫ liftSub A σ :=
  congrArg (fun t => pair (NativeSquare.squareBase Δ ≫ σ) t)
    (NativeSquare.fill_reindex F hF false (Term.reindex a (projection (interval Γ)))
      (pathApp q) (pathApp p) (pathApp_zero p) ((pathApp_one p).trans (pathApp_zero q).symm) σ).symm

include hG in
private theorem composite_reindex_of_boundaries
    (P₀' : Term.reindex (Term.reindex P (intervalSub σ)) (endpointSub Δ false) =
      Term.convert (line_zero (reindex B (liftSub A σ)) (homogeneousReindex p σ)).symm (Term.reindex x σ))
    (P₁' : Term.convert (line_one (reindex B (liftSub A σ)) (homogeneousReindex p σ))
      (Term.reindex (Term.reindex P (intervalSub σ)) (endpointSub Δ true)) = Term.reindex y σ)
    (Q₀' : Term.reindex (Term.reindex Q (intervalSub σ)) (endpointSub Δ false) =
      Term.convert (line_zero (reindex B (liftSub A σ)) (homogeneousReindex q σ)).symm (Term.reindex y σ)) : HEq
    (composite (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ)) (G.reindex (liftSub A σ))
      (homogeneousReindex p σ) (homogeneousReindex q σ) (Term.reindex x σ) (Term.reindex y σ)
      (Term.reindex P (intervalSub σ)) (Term.reindex Q (intervalSub σ)) P₀' P₁' Q₀')
    (Term.reindex (composite F hF B G p q x y P Q P₀ P₁ Q₀) (intervalSub σ)) := by
  let L := intervalSub σ
  let LL := intervalSub L
  let S := squareMap F p q
  let S' := squareMap (F.reindex σ) (homogeneousReindex p σ) (homogeneousReindex q σ)
  let l := left F hF B p q x
  let r := right F hF B p q Q
  let z := bottom F hF B p q P
  let l' := left (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (Term.reindex x σ)
  let r' := right (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (Term.reindex Q L)
  let z' := bottom (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (Term.reindex P L)
  have h₀ := bottom_zero F hF B p q x P P₀
  have h₁ := bottom_one F hF B p q y P Q P₁ Q₀
  have h₀' := bottom_zero (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (Term.reindex x σ) (Term.reindex P L) P₀'
  have h₁' := bottom_one (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (homogeneousReindex p σ) (homogeneousReindex q σ) (Term.reindex y σ) (Term.reindex P L)
    (Term.reindex Q L) P₁' Q₀'
  have hl : HEq l' (Term.reindex l L) := (convert_heq _ _).trans
    (convert_reindex_heq (squareFamily_left F hF B p q).symm
      (Term.reindex x (projection (interval Γ))) L).symm
  have hr : HEq r' (Term.reindex r L) := (convert_heq _ _).trans (convert_reindex_heq _ _ _).symm
  have hz : HEq z' (Term.reindex z L) := (convert_heq _ _).trans (convert_reindex_heq _ _ _).symm
  have hs := squareMap_reindex F hF p q σ
  have hn := DependentSquare.fill_reindex (squareFamily F B p q) (G.reindex S) (hG.reindex _)
    l r z h₀ h₁ σ
  have hc := fill_heq ((G.reindex (liftSub A σ)).reindex S') ((G.reindex S).reindex LL)
    l' r' z' h₀' h₁' (Term.reindex l L) (Term.reindex r L) (Term.reindex z L)
    (congrArg (fun t => Term.reindex t σ) h₀) (congrArg (fun t => Term.reindex t σ) h₁)
    (congrArg (fun t => reindex B t) hs.symm) (filling_reindex_heq G hs.symm) hl hr hz
  have ht := term_reindex_heq (congrArg (fun t => reindex B t) hs.symm)
    (hc.trans (heq_of_eq hn)) (endpointSub (total (interval Δ)) true)
  exact (convert_heq _ _).trans (ht.trans
    (convert_reindex_heq (squareFamily_one F hF B p q)
      (Term.reindex (filled F hF B G p q x y P Q P₀ P₁ Q₀)
        (endpointSub (total (interval Γ)) true)) L).symm)

include hG in
theorem composite_reindex : HEq
    (composite (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ)) (G.reindex (liftSub A σ))
      (homogeneousReindex p σ) (homogeneousReindex q σ) (Term.reindex x σ) (Term.reindex y σ)
      (Term.reindex P (intervalSub σ)) (Term.reindex Q (intervalSub σ))
      ((congrArg (fun t => Term.reindex t σ) P₀).trans (convert_reindex _ _ _))
      ((convert_reindex _ _ _).symm.trans (congrArg (fun t => Term.reindex t σ) P₁))
      ((congrArg (fun t => Term.reindex t σ) Q₀).trans (convert_reindex _ _ _)))
    (Term.reindex (composite F hF B G p q x y P Q P₀ P₁ Q₀) (intervalSub σ)) :=
  composite_reindex_of_boundaries F hF B G hG p q x y P Q P₀ P₁ Q₀ σ _ _ _

noncomputable def rebuiltTop (H : Filling (reindex B (liftSub A σ))) (hH : H.Lawful) :=
  independentTop (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ))
    (G.reindex (liftSub A σ)) (hG.reindex _)
    (homogeneousReindex p σ) (homogeneousReindex q σ)
    (Term.reindex x σ) (Term.reindex y σ) (Term.reindex P (intervalSub σ))
    (Term.reindex Q (intervalSub σ))
    ((congrArg (fun t => Term.reindex t σ) P₀).trans (convert_reindex _ _ _))
    ((convert_reindex _ _ _).symm.trans (congrArg (fun t => Term.reindex t σ) P₁))
    ((congrArg (fun t => Term.reindex t σ) Q₀).trans (convert_reindex _ _ _)) H hH

theorem rebuiltTop_source (H : Filling (reindex B (liftSub A σ))) (hH : H.Lawful) : HEq
    (Term.reindex (pathApp (rebuiltTop F hF B G hG p q x y P Q P₀ P₁ Q₀ σ H hH))
      (endpointSub (total (interval Δ)) false))
    (Term.reindex (composite F hF B G p q x y P Q P₀ P₁ Q₀) (intervalSub σ)) :=
  (heq_of_eq (pathApp_zero _)).trans (composite_reindex F hF B G hG p q x y P Q P₀ P₁ Q₀ σ)

theorem rebuiltTop_target (H : Filling (reindex B (liftSub A σ))) (hH : H.Lawful) :
    Term.reindex (pathApp (rebuiltTop F hF B G hG p q x y P Q P₀ P₁ Q₀ σ H hH))
      (endpointSub (total (interval Δ)) true) =
    composite (F.reindex σ) (hF.reindex _) (reindex B (liftSub A σ)) H
      (homogeneousReindex p σ) (homogeneousReindex q σ) (Term.reindex x σ) (Term.reindex y σ)
      (Term.reindex P (intervalSub σ)) (Term.reindex Q (intervalSub σ))
      ((congrArg (fun t => Term.reindex t σ) P₀).trans (convert_reindex _ _ _))
      ((convert_reindex _ _ _).symm.trans (congrArg (fun t => Term.reindex t σ) P₁))
      ((congrArg (fun t => Term.reindex t σ) Q₀).trans (convert_reindex _ _ _)) :=
  pathApp_one _

end SquareKit.Cubical.Cartesian.DependentPasting
