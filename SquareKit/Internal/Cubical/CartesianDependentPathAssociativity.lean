import SquareKit.Internal.Cubical.CartesianNativePathAssociativity
import SquareKit.Internal.Cubical.CartesianPropositionExtension
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A))
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c d : Term (sigma A B)}
    (p : Term (homogeneousPath (sigma A B) a b))
    (q : Term (homogeneousPath (sigma A B) b c))
    (r : Term (homogeneousPath (sigma A B) c d))

theorem square_sigma_first :
    Term.map (Functor.whiskerLeft (NativeSquare.squareBase Γ).mapElements (PropositionExtension.first B))
      (square (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q r) =
    square F hF (homogeneousPathMap (PropositionExtension.first B) p)
      (homogeneousPathMap (PropositionExtension.first B) q)
      (homogeneousPathMap (PropositionExtension.first B) r) :=
  square_map (PropositionExtension.first B) (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    F hF (fun _ _ _ _ => rfl) p q r

end SquareKit.Cubical.Cartesian.NativeAssociativity

namespace SquareKit.Cubical.Cartesian.DependentAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A))
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c d : Term (sigma A B)}
    (p : Term (homogeneousPath (sigma A B) a b))
    (q : Term (homogeneousPath (sigma A B) b c))
    (r : Term (homogeneousPath (sigma A B) c d))

noncomputable def totalSquare : Term (sigma (reindex A (NativeSquare.squareBase Γ))
    (reindex B (liftSub A (NativeSquare.squareBase Γ)))) := NativeAssociativity.square
  (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q r
noncomputable def baseSquare : Term (reindex A (NativeSquare.squareBase Γ)) := NativeAssociativity.square F hF
  (homogeneousPathMap (PropositionExtension.first B) p)
  (homogeneousPathMap (PropositionExtension.first B) q)
  (homogeneousPathMap (PropositionExtension.first B) r)
theorem first : baseSquare B F hF p q r = sigmaFst (totalSquare B F hF G hG p q r) :=
  (NativeAssociativity.square_sigma_first B F hF G hG p q r).symm

noncomputable def square : Term (reindex (reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (pair (𝟙 _) (baseSquare B F hF p q r))) :=
  Term.sigmaSndOver (B := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r)

theorem reconstruct : sigmaIntro (B := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (baseSquare B F hF p q r) (square B F hF G hG p q r) = totalSquare B F hF G hG p q r :=
  Term.sigmaIntro_sigmaSndOver _ _ (first B F hF G hG p q r)

theorem square_left : HEq
    (Term.reindex (square B F hF G hG p q r) (intervalSub (endpointSub Γ false)))
    (Term.reindex (sigmaSnd a) (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex A (NativeSquare.squareBase Γ)) (Y := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r) (intervalSub (endpointSub Γ false)) (Term.reindex a (projection (interval Γ)))
    (NativeAssociativity.square_left
      (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q r)

theorem square_right : HEq
    (Term.reindex (square B F hF G hG p q r) (intervalSub (endpointSub Γ true)))
    (Term.reindex (sigmaSnd d) (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex A (NativeSquare.squareBase Γ)) (Y := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r) (intervalSub (endpointSub Γ true)) (Term.reindex d (projection (interval Γ)))
    (NativeAssociativity.square_right
      (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q r)

theorem square_zero : HEq
    (Term.reindex (square B F hF G hG p q r) (endpointSub (total (interval Γ)) false))
    (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ))))
      (pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p
        (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) q r)))) :=
  Term.sigmaSndOver_reindex (X := reindex A (NativeSquare.squareBase Γ)) (Y := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r) (endpointSub (total (interval Γ)) false) (pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) q r)))
    (NativeAssociativity.square_zero
      (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q r)

theorem square_one : HEq
    (Term.reindex (square B F hF G hG p q r) (endpointSub (total (interval Γ)) true))
    (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ))))
      (pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
        (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q) r))) :=
  Term.sigmaSndOver_reindex (X := reindex A (NativeSquare.squareBase Γ)) (Y := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r) (endpointSub (total (interval Γ)) true) (pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q) r))
    (NativeAssociativity.square_one
      (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q r)

end SquareKit.Cubical.Cartesian.DependentAssociativity

namespace SquareKit.Cubical.Cartesian.DependentPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A))
    {a b : Term A} (p : Term (homogeneousPath A a b))
    (x : Term (fiber B a)) (y : Term (fiber B b)) (P : Term (line B p))
    (P₀ : Term.reindex P (endpointSub Γ false) = Term.convert (line_zero B p).symm x)
    (P₁ : Term.convert (line_one B p) (Term.reindex P (endpointSub Γ true)) = y)

def totalBody : Term (sigma (reindex A (projection (interval Γ)))
    (reindex B (liftSub A (projection (interval Γ))))) := sigmaIntro (pathApp p) P

include P₀ in
theorem totalBody_zero : Term.reindex (totalBody B p P) (endpointSub Γ false) = sigmaIntro a x := by
  apply Term.ext
  intro z
  apply Sigma.ext (congrArg (fun t => t.val z) (pathApp_zero p))
  exact (heq_of_eq (congrArg (fun t => t.val z) P₀)).trans (Term.convert_val_heq _ _ z)

include P₁ in
theorem totalBody_one : Term.reindex (totalBody B p P) (endpointSub Γ true) = sigmaIntro b y := by
  apply Term.ext
  intro z
  apply Sigma.ext (congrArg (fun t => t.val z) (pathApp_one p))
  exact (Term.convert_val_heq (line_one B p) (Term.reindex P (endpointSub Γ true)) z).symm.trans
    (heq_of_eq (congrArg (fun t => t.val z) P₁))

def totalPath : Term (homogeneousPath (sigma A B) (sigmaIntro a x) (sigmaIntro b y)) :=
  pathLam (totalBody B p P) (totalBody_zero B p x P P₀) (totalBody_one B p y P P₁)

theorem totalPath_first : homogeneousPathMap (PropositionExtension.first B) (totalPath B p x y P P₀ P₁) = p := by
  apply pathApp_injective
  rfl

theorem totalPath_second : HEq
    (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ))))
      (pathApp (totalPath B p x y P P₀ P₁))) P := HEq.rfl

end SquareKit.Cubical.Cartesian.DependentPasting

namespace SquareKit.Cubical.Cartesian.DependentPasting
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    (B : Family (total A)) (G : Filling B) (hG : G.Lawful)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))
    (x : Term (fiber B a)) (y : Term (fiber B b)) (z : Term (fiber B c))
    (P : Term (line B p)) (Q : Term (line B q))
    (P₀ : Term.reindex P (endpointSub Γ false) = Term.convert (line_zero B p).symm x)
    (P₁ : Term.convert (line_one B p) (Term.reindex P (endpointSub Γ true)) = y)
    (Q₀ : Term.reindex Q (endpointSub Γ false) = Term.convert (line_zero B q).symm y)
    (Q₁ : Term.convert (line_one B q) (Term.reindex Q (endpointSub Γ true)) = z)

noncomputable def totalBox := NativeSquare.box false
  (Term.reindex (sigmaIntro a x) (projection (interval Γ)))
  (pathApp (totalPath B q y z Q Q₀ Q₁)) (pathApp (totalPath B p x y P P₀ P₁))
  (pathApp_zero (totalPath B p x y P P₀ P₁))
  ((pathApp_one (totalPath B p x y P P₀ P₁)).trans (pathApp_zero (totalPath B q y z Q Q₀ Q₁)).symm)

noncomputable def baseBox := NativeSquare.box false
  (Term.reindex a (projection (interval Γ))) (pathApp q) (pathApp p)
  (pathApp_zero p) ((pathApp_one p).trans (pathApp_zero q).symm)

theorem totalBox_first : OpenBox.sigmaFst
    (B := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁) = baseBox p q :=
  NativeSquare.box_map_hom (PropositionExtension.first B) false
    (Term.reindex (sigmaIntro a x) (projection (interval Γ)))
    (pathApp (totalPath B q y z Q Q₀ Q₁)) (pathApp (totalPath B p x y P P₀ P₁))
    (pathApp_zero (totalPath B p x y P P₀ P₁))
    ((pathApp_one (totalPath B p x y P P₀ P₁)).trans (pathApp_zero (totalPath B q y z Q Q₀ Q₁)).symm)

include hF in
theorem totalBox_fills : (OpenBox.sigmaFst
    (B := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁)).Fills (square F p q) := by
  rw [totalBox_first]
  exact hF.fills _ _ _ (baseBox p q)

noncomputable def fieldBox := OpenBox.sigmaSnd
  (B := reindex B (liftSub A (NativeSquare.squareBase Γ)))
  (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁) (square F p q)
  (totalBox_fills F hF B p q x y z P Q P₀ P₁ Q₀ Q₁)

private theorem second_heq {α : Type u} {β : α → Type u} {s t : Sigma β}
    (h : s = t) : HEq s.2 t.2 := by cases h; rfl

private theorem sides_face : NativeSquare.sides Γ = (DependentSquare.face (Γ := Γ)) := by
  apply Subcontext.ext
  intro w
  exact or_congr (NativeSquare.endpoint_iff false w) (NativeSquare.endpoint_iff true w)

private theorem box_heq {Ξ : Context.{u}} {D : Family (total (interval Ξ))}
    {φ ψ : Subcontext Ξ} {ρ : Term (interval Ξ)} (hφ : φ = ψ)
    (s : OpenBox D φ ρ) (t : OpenBox D ψ ρ)
    (ht : ∀ w hw hw', s.tube.val w hw = t.tube.val w hw') (hb : s.base = t.base) : HEq s t := by
  cases hφ
  apply heq_of_eq
  apply OpenBox.ext
  · apply PartialSection.ext
    intro w hw
    exact ht w hw hw
  · exact hb

theorem fieldBox_eq : HEq (fieldBox F hF B p q x y z P Q P₀ P₁ Q₀ Q₁) (
    DependentSquare.box (squareFamily F B p q)
      (left F hF B p q x) (right F hF B p q Q) (bottom F hF B p q P)
      (bottom_zero F hF B p q x P P₀) (bottom_one F hF B p q y P Q P₁ Q₀)) := by
  apply box_heq sides_face
  · intro w hw hw'
    have h := PartialSection.sigmaSnd_val
      (B := reindex B (liftSub A (NativeSquare.squareBase Γ)))
      (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁).tube (square F p q)
      (totalBox_fills F hF B p q x y z P Q P₀ P₁ Q₀ Q₁).2 w hw
    rcases hw with hw | hw
    · have ht := NativeSquare.tube_left
        (Term.reindex (sigmaIntro a x) (projection (interval Γ)))
        (pathApp (totalPath B q y z Q Q₀ Q₁)) w hw
      have hd := DependentSquare.tube_left (squareFamily F B p q)
        (left F hF B p q x) (right F hF B p q Q) w
        ((NativeSquare.endpoint_iff false _).mp hw)
      apply eq_of_heq
      exact (h.trans (second_heq ht)).trans
        ((Term.convert_val_heq (squareFamily_left F hF B p q).symm
          (Term.reindex x (projection (interval Γ)))
          ((intervalSub (projection (interval Γ))).mapElements.obj w)).symm.trans hd.symm)
    · have ht := NativeSquare.tube_right
        (Term.reindex (sigmaIntro a x) (projection (interval Γ)))
        (pathApp (totalPath B q y z Q Q₀ Q₁)) w hw
      have hd := DependentSquare.tube_right (squareFamily F B p q)
        (left F hF B p q x) (right F hF B p q Q) w
        ((NativeSquare.endpoint_iff true _).mp hw)
      apply eq_of_heq
      exact (h.trans (second_heq ht)).trans
        ((Term.convert_val_heq (squareFamily_right F hF B p q).symm Q
          ((intervalSub (projection (interval Γ))).mapElements.obj w)).symm.trans hd.symm)
  · apply Term.ext
    intro w
    apply eq_of_heq
    exact (Term.sigmaSndOver_val
      (B := reindex (reindex B (liftSub A (NativeSquare.squareBase Γ)))
        (liftSub (reindex A (NativeSquare.squareBase Γ))
          (graph (endpoint (total (interval Γ)) false))))
      (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁).base
      (Term.reindex (square F p q) (graph (endpoint (total (interval Γ)) false)))
      (totalBox_fills F hF B p q x y z P Q P₀ P₁ Q₀ Q₁).1 w).trans
      (Term.convert_val_heq (squareFamily_zero F hF B p q).symm P w).symm

private theorem sum_fill {Ξ Ω : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (K : Filling X) (hK : K.Lawful) (L : Filling Y)
    (s : total (interval Ω) ⟶ Ξ) (φ : Subcontext Ω) (ρ : Term (interval Ω))
    (b : OpenBox (reindex (sigma X Y) s) φ ρ) (a : Term (reindex X s))
    (ha : (OpenBox.sigmaFst (B := reindex Y (liftSub X s)) b).Fills a)
    (h : K.fill s φ ρ (OpenBox.sigmaFst (B := reindex Y (liftSub X s)) b) = a) :
    (sigmaFilling K hK L).fill s φ ρ b =
      sigmaIntro (B := reindex Y (liftSub X s)) a
        (L.fill (pair s a) φ ρ (OpenBox.sigmaSnd (B := reindex Y (liftSub X s)) b a ha)) := by
  cases h
  rfl

private theorem fill_box_heq {Ξ : Context.{u}} {D : Family (total (interval Ξ))}
    (K : Filling D) {φ ψ : Subcontext Ξ} {ρ : Term (interval Ξ)} (hφ : φ = ψ)
    (s : OpenBox D φ ρ) (t : OpenBox D ψ ρ) (h : HEq s t) :
    K.fill (𝟙 _) φ ρ s = K.fill (𝟙 _) ψ ρ t := by
  cases hφ
  cases eq_of_heq h
  rfl

theorem total_filled : square (sigmaFilling F hF G)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) =
    sigmaIntro (B := reindex B (liftSub A (NativeSquare.squareBase Γ)))
      (square F p q) (filled F hF B G p q x y P Q P₀ P₁ Q₀) := by
  have ha := congrArg (F.fill (NativeSquare.squareBase Γ) (NativeSquare.sides Γ)
    (endpoint (total (interval Γ)) false)) (totalBox_first B p q x y z P Q P₀ P₁ Q₀ Q₁)
  have h := sum_fill F hF G (NativeSquare.squareBase Γ) (NativeSquare.sides Γ)
    (endpoint (total (interval Γ)) false) (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁)
    (square F p q) (totalBox_fills F hF B p q x y z P Q P₀ P₁ Q₀ Q₁) ha
  have hk := fill_box_heq (G.reindex (squareMap F p q)) sides_face
    (fieldBox F hF B p q x y z P Q P₀ P₁ Q₀ Q₁) _
    (fieldBox_eq F hF B p q x y z P Q P₀ P₁ Q₀ Q₁)
  exact h.trans (congrArg (sigmaIntro (B := reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (square F p q)) hk)

include hG Q₁ in
theorem total_composite : homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) =
    totalPath B (homogeneousConcat F hF p q) x z
      (composite F hF B G p q x y P Q P₀ P₁ Q₀)
      (composite_zero F hF B G hG p q x y P Q P₀ P₁ Q₀)
      (composite_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁) := by
  apply pathApp_injective
  exact congrArg (fun t => Term.reindex t (endpointSub (total (interval Γ)) true))
    (total_filled F hF B G p q x y z P Q P₀ P₁ Q₀ Q₁)

end SquareKit.Cubical.Cartesian.DependentPasting

namespace SquareKit.Cubical.Cartesian.DependentAssociativity.Sections
open CategoryTheory DependentPasting
universe u
variable {Γ : Context.{u}} {A : Family Γ}
    (F : Filling A) (hF : F.Lawful) (B : Family (total A)) (G : Filling B) (hG : G.Lawful)
    {a b c d : Term A}
    (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c)) (r : Term (homogeneousPath A c d))
    (x : Term (fiber B a)) (y : Term (fiber B b)) (z : Term (fiber B c)) (w : Term (fiber B d))
    (P : Term (line B p)) (Q : Term (line B q)) (R : Term (line B r))
    (P₀ : Term.reindex P (endpointSub Γ false) = Term.convert (line_zero B p).symm x)
    (P₁ : Term.convert (line_one B p) (Term.reindex P (endpointSub Γ true)) = y)
    (Q₀ : Term.reindex Q (endpointSub Γ false) = Term.convert (line_zero B q).symm y)
    (Q₁ : Term.convert (line_one B q) (Term.reindex Q (endpointSub Γ true)) = z)
    (R₀ : Term.reindex R (endpointSub Γ false) = Term.convert (line_zero B r).symm z)
    (R₁ : Term.convert (line_one B r) (Term.reindex R (endpointSub Γ true)) = w)

noncomputable def pq := composite F hF B G p q x y P Q P₀ P₁ Q₀
noncomputable def qr := composite F hF B G q r y z Q R Q₀ Q₁ R₀

include hG in
theorem pq_zero : Term.reindex (pq F hF B G p q x y P Q P₀ P₁ Q₀) (endpointSub Γ false) =
    Term.convert (line_zero B (homogeneousConcat F hF p q)).symm x :=
  composite_zero F hF B G hG p q x y P Q P₀ P₁ Q₀

include hG Q₁ in
theorem pq_one : Term.convert (line_one B (homogeneousConcat F hF p q))
    (Term.reindex (pq F hF B G p q x y P Q P₀ P₁ Q₀) (endpointSub Γ true)) = z :=
  composite_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁

include hG in
theorem qr_zero : Term.reindex (qr F hF B G q r y z Q R Q₀ Q₁ R₀) (endpointSub Γ false) =
    Term.convert (line_zero B (homogeneousConcat F hF q r)).symm y :=
  composite_zero F hF B G hG q r y z Q R Q₀ Q₁ R₀

include hG R₁ in
theorem qr_one : Term.convert (line_one B (homogeneousConcat F hF q r))
    (Term.reindex (qr F hF B G q r y z Q R Q₀ Q₁ R₀) (endpointSub Γ true)) = w :=
  composite_one F hF B G hG q r y z w Q R Q₀ Q₁ R₀ R₁

noncomputable def rightComposite := composite F hF B G p (homogeneousConcat F hF q r) x y P
  (qr F hF B G q r y z Q R Q₀ Q₁ R₀) P₀ P₁ (qr_zero F hF B G hG q r y z Q R Q₀ Q₁ R₀)
noncomputable def leftComposite := composite F hF B G (homogeneousConcat F hF p q) r x z
  (pq F hF B G p q x y P Q P₀ P₁ Q₀) R
  (pq_zero F hF B G hG p q x y P Q P₀ P₁ Q₀)
  (pq_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁) R₀

theorem base_eq : DependentAssociativity.baseSquare B F hF
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁) =
    NativeAssociativity.square F hF p q r := by
  unfold DependentAssociativity.baseSquare
  rw [totalPath_first, totalPath_first, totalPath_first]
  rfl

noncomputable def cell : Term (reindex (reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (pair (𝟙 _) (NativeAssociativity.square F hF p q r))) :=
  Term.convert (congrArg (fun t => reindex (reindex B (liftSub A (NativeSquare.squareBase Γ)))
    (pair (𝟙 _) t)) (base_eq F hF B p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁))
    (DependentAssociativity.square B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))

private theorem convert_reindex_heq {Ξ Ω : Context.{u}} {X Y : Family Ξ}
    (h : X = Y) (s : Term X) (σ : Ω ⟶ Ξ) :
    HEq (Term.reindex (Term.convert h s) σ) (Term.reindex s σ) := by cases h; rfl

theorem cell_left : HEq (Term.reindex
    (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁) (intervalSub (endpointSub Γ false)))
    (Term.reindex x (projection (interval Γ))) :=
  (convert_reindex_heq _ _ _).trans
    (DependentAssociativity.square_left B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))

theorem cell_right : HEq (Term.reindex
    (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁) (intervalSub (endpointSub Γ true)))
    (Term.reindex w (projection (interval Γ))) :=
  (convert_reindex_heq _ _ _).trans
    (DependentAssociativity.square_right B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))

theorem right_body : pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁)
    (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
      (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))) =
    totalBody B (homogeneousConcat F hF p (homogeneousConcat F hF q r))
      (rightComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) := by
  have hi := total_composite F hF B G hG q r y z w Q R Q₀ Q₁ R₀ R₁
  have ho := total_composite F hF B G hG p (homogeneousConcat F hF q r) x y w P
    (qr F hF B G q r y z Q R Q₀ Q₁ R₀) P₀ P₁
    (qr_zero F hF B G hG q r y z Q R Q₀ Q₁ R₀)
    (qr_one F hF B G hG q r y z w Q R Q₀ Q₁ R₀ R₁)
  exact congrArg pathApp ((congrArg
    (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
      (totalPath B p x y P P₀ P₁)) hi).trans ho)

theorem left_body : pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁))
    (totalPath B r z w R R₀ R₁)) =
    totalBody B (homogeneousConcat F hF (homogeneousConcat F hF p q) r)
      (leftComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) := by
  have hi := total_composite F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁
  have ho := total_composite F hF B G hG (homogeneousConcat F hF p q) r x z w
    (pq F hF B G p q x y P Q P₀ P₁ Q₀) R
    (pq_zero F hF B G hG p q x y P Q P₀ P₁ Q₀)
    (pq_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁) R₀ R₁
  exact congrArg pathApp ((congrArg (fun t =>
    homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) t
      (totalPath B r z w R R₀ R₁)) hi).trans ho)

private theorem snd_heq {Ξ : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (s t : Term (sigma X Y)) (h : s = t) : HEq (sigmaSnd s) (sigmaSnd t) := by cases h; rfl

theorem cell_zero : HEq (Term.reindex
    (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)
    (endpointSub (total (interval Γ)) false))
    (rightComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) :=
  (convert_reindex_heq _ _ _).trans
    ((DependentAssociativity.square_zero B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁)).trans
      (snd_heq (X := reindex A (projection (interval Γ)))
        (Y := reindex B (liftSub A (projection (interval Γ)))) _ _
        (right_body F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)))

theorem cell_one : HEq (Term.reindex
    (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)
    (endpointSub (total (interval Γ)) true))
    (leftComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) :=
  (convert_reindex_heq _ _ _).trans
    ((DependentAssociativity.square_one B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁)).trans
      (snd_heq (X := reindex A (projection (interval Γ)))
        (Y := reindex B (liftSub A (projection (interval Γ)))) _ _
        (left_body F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)))

end SquareKit.Cubical.Cartesian.DependentAssociativity.Sections
