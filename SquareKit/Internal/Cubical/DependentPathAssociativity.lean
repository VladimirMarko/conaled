import SquareKit.Internal.Cubical.NativeStructureCoherence
import SquareKit.Internal.Cubical.DependentPasting
import SquareKit.Internal.Cubical.NativePathAssociativity
import SquareKit.Internal.Cubical.PropositionExtension
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Presheaf.NativeAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A))
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    (a : Term (sigma A B)) {b c d : Term (sigma A B)}
    (p : Term (homogeneousPath (sigma A B) a b))
    (q : Term (homogeneousPath (sigma A B) b c))
    (r : Term (homogeneousPath (sigma A B) c d))

theorem square_sigma_first :
    Term.map (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements (PropositionExtension.first B))
      (square (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) a p q r) =
    square F hF (Term.map (PropositionExtension.first B) a)
      (homogeneousPathMap (PropositionExtension.first B) p)
      (homogeneousPathMap (PropositionExtension.first B) q)
      (homogeneousPathMap (PropositionExtension.first B) r) :=
  (square_map (PropositionExtension.first B) (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    F hF (fun _ _ _ => rfl) a p q r).symm

end SquareKit.Cubical.Presheaf.NativeAssociativity

namespace SquareKit.Cubical.Presheaf.DependentAssociativity
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (B : Family (total A))
    (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
    {a b c d : Term (sigma A B)}
    (p : Term (homogeneousPath (sigma A B) a b))
    (q : Term (homogeneousPath (sigma A B) b c))
    (r : Term (homogeneousPath (sigma A B) c d))

noncomputable def totalSquare : Term (sigma (reindex A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (reindex B (liftSub A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))) := NativeAssociativity.square
  (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) a p q r
noncomputable def baseSquare : Term (reindex A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) := NativeAssociativity.square F hF (Term.map (PropositionExtension.first B) a)
  (homogeneousPathMap (PropositionExtension.first B) p)
  (homogeneousPathMap (PropositionExtension.first B) q)
  (homogeneousPathMap (PropositionExtension.first B) r)
theorem first : baseSquare B F hF p q r = sigmaFst (totalSquare B F hF G hG p q r) :=
  (NativeAssociativity.square_sigma_first B F hF G hG a p q r).symm

noncomputable def square : Term (reindex (reindex B (liftSub A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))
    (pair (𝟙 _) (baseSquare B F hF p q r))) :=
  Term.sigmaSndOver (B := reindex B (liftSub A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r)

theorem reconstruct : sigmaIntro (B := reindex B (liftSub A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))
    (baseSquare B F hF p q r) (square B F hF G hG p q r) = totalSquare B F hF G hG p q r :=
  Term.sigmaIntro_sigmaSndOver _ _ (first B F hF G hG p q r)

theorem square_left : HEq
    (Term.reindex (square B F hF G hG p q r) (endpointSub (total (interval Γ)) false))
    (Term.reindex (sigmaSnd a) (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (Y := reindex B (liftSub A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r) (endpointSub (total (interval Γ)) false) (Term.reindex a (projection (interval Γ)))
    (NativeAssociativity.square_left
      (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) a p q r)

theorem square_right : HEq
    (Term.reindex (square B F hF G hG p q r) (endpointSub (total (interval Γ)) true))
    (Term.reindex (sigmaSnd d) (projection (interval Γ))) :=
  Term.sigmaSndOver_reindex (X := reindex A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (Y := reindex B (liftSub A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r) (endpointSub (total (interval Γ)) true) (Term.reindex d (projection (interval Γ)))
    (NativeAssociativity.square_right
      (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) a p q r)

noncomputable def rightBody : Term (sigma (reindex A (projection (interval Γ)))
    (reindex B (liftSub A (projection (interval Γ))))) :=
  pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p
    (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) q r))
noncomputable def leftBody : Term (sigma (reindex A (projection (interval Γ)))
    (reindex B (liftSub A (projection (interval Γ))))) :=
  pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) p q) r)

private theorem second_heq {Ξ : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (s t : Term (sigma X Y)) (h : s = t) : HEq (sigmaSnd s) (sigmaSnd t) := by cases h; rfl

theorem square_zero : HEq
    (Term.reindex (square B F hF G hG p q r) (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
    (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ))))
      (rightBody B F hF G hG p q r)) := by
  let σ := liftSub (interval (total (interval Γ))) (endpointSub Γ false)
  have h := Term.sigmaSndOver_reindex
    (X := reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r) σ (Term.reindex (totalSquare B F hF G hG p q r) σ) rfl
  have he := second_heq (X := reindex A (projection (interval Γ)))
    (Y := reindex B (liftSub A (projection (interval Γ))))
    (Term.reindex (totalSquare B F hF G hG p q r) σ) (rightBody B F hF G hG p q r)
    (NativeAssociativity.square_zero (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) a p q r)
  exact h.trans he

theorem square_one : HEq
    (Term.reindex (square B F hF G hG p q r) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (sigmaSnd (B := reindex B (liftSub A (projection (interval Γ))))
      (leftBody B F hF G hG p q r)) :=
  Term.sigmaSndOver_reindex (X := reindex A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) (Y := reindex B (liftSub A ((projection (interval (total (interval Γ))) ≫ projection (interval Γ)))))
    (totalSquare B F hF G hG p q r) (baseSquare B F hF p q r)
    (first B F hF G hG p q r) (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) (leftBody B F hF G hG p q r)
    (NativeAssociativity.square_one
      (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG) a p q r)

end SquareKit.Cubical.Presheaf.DependentAssociativity

namespace SquareKit.Cubical.Presheaf.DependentPasting
open CategoryTheory NativeTransportComposition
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

end SquareKit.Cubical.Presheaf.DependentPasting

namespace SquareKit.Cubical.Presheaf.StructureIdentity.Coherence.SigmaConcat
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A B : Family Γ} (f : A ⟶ B)
    {a b c : Term A} (p : Term (homogeneousPath A a b)) (q : Term (homogeneousPath A b c))

theorem bodyBox_map :
    bodyBox (homogeneousPathMap f p) (homogeneousPathMap f q) =
      (bodyBox p q).map (Functor.whiskerLeft
        (pathFillingContext (liftSub (interval Γ) (𝟙 Γ)) ≫
          projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f) := by
  have h := SelectedPathTransport.box_map
    (Functor.whiskerLeft
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ)).mapElements f)
    (liftSub (interval Γ) (𝟙 Γ)) (Cofibration.bot Γ)
    (OpenBox.empty (reindex (NativeConcat.line q) (liftSub (interval Γ) (𝟙 Γ)))
      (Term.map (NativeConcat.startIso q).inv p))
  have hb := OpenBox.map_empty (NativeConcat.mapLine (a := a) f q)
    (Term.map (NativeConcat.startIso q).inv p)
  have hi := congrArg (OpenBox.empty (NativeConcat.line (a := Term.map f a)
    (homogeneousPathMap f q))) (NativeConcat.initial_map f p q)
  have he := hb.trans hi
  exact (congrArg (pathFillingBox (liftSub (interval Γ) (𝟙 Γ)) (Cofibration.bot Γ)) he).symm.trans h

end SquareKit.Cubical.Presheaf.StructureIdentity.Coherence.SigmaConcat

namespace SquareKit.Cubical.Presheaf.NativeTransportComposition
open CategoryTheory
universe u
variable {Γ : Context.{u}} {B : Family (total (interval (total (interval Γ))))}
    (F : Filling B) (hF : F.Lawful)
    (l : Term (reindex B (endpointSub (total (interval Γ)) false)))
    (r : Term (reindex B (endpointSub (total (interval Γ)) true)))
    (p : Term (reindex (path B l r) (endpointSub Γ false)))

theorem squareLift_body : pathApp (squareLift F hF l r p) =
    (F.fill (pathFillingContext (𝟙 (total (interval Γ)))) (pathBoundaryFace (Cofibration.bot Γ))
      (pathFillingBox (𝟙 _) (Cofibration.bot Γ) (OpenBox.empty _ p))).reindex (swapIntervals Γ) := by
  exact congrArg pathApp (pathFillingResult_normalize
    (𝟙 (total (interval Γ))) (Cofibration.bot Γ) (OpenBox.empty _ p) _ _)
theorem squareTop_body : pathApp (squareTop F hF l r p) =
    (pathApp (squareLift F hF l r p)).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) :=
  pathApp_reindex (squareLift F hF l r p) (endpointSub Γ true)

end SquareKit.Cubical.Presheaf.NativeTransportComposition

namespace SquareKit.Cubical.Presheaf
open CategoryTheory
universe u
section
variable {Γ Δ : Context.{u}} {B : Family (total (interval Γ))}
    {a₀ : Term (reindex B (endpointSub Γ false))}
    {a₁ : Term (reindex B (endpointSub Γ true))}
    (p : total (interval Δ) ⟶ Γ) (φ : Cofibration Δ)
    (b : OpenBox (reindex (path B a₀ a₁) p) φ)
    (w : (total (interval (total (interval Δ)))).Elements)
    (hw : ((pathBoundaryFace φ).reindex (projection (interval (total (interval Δ))))).Full w)

theorem bodyBox_tube_zero
    (h₀ : (intervalFace (total (interval Δ)) false).Full ((swapIntervals Δ).mapElements.obj w)) :
    HEq ((pathFillingBox p φ b).tube.val w hw)
      ((a₀.reindex p).val ((projection (interval (total (interval Δ)))).mapElements.obj
        ((swapIntervals Δ).mapElements.obj w))) :=
  PartialSection.pathBoundary_zero (b.tube.map (pathReindex B a₀ a₁ p)) ((swapIntervals Δ).mapElements.obj w) hw h₀

theorem bodyBox_tube_one
    (h₁ : (intervalFace (total (interval Δ)) true).Full ((swapIntervals Δ).mapElements.obj w)) :
    HEq ((pathFillingBox p φ b).tube.val w hw)
      ((a₁.reindex p).val ((projection (interval (total (interval Δ)))).mapElements.obj
        ((swapIntervals Δ).mapElements.obj w))) :=
  PartialSection.pathBoundary_one (b.tube.map (pathReindex B a₀ a₁ p)) ((swapIntervals Δ).mapElements.obj w) hw h₁
end
end SquareKit.Cubical.Presheaf

namespace SquareKit.Cubical.Presheaf.DependentPasting
open CategoryTheory NativeTransportComposition StructureIdentity.Coherence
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

def bodyBase (Γ : Context.{u}) :=
  pathFillingContext (liftSub (interval Γ) (𝟙 Γ)) ≫
    projection (interval (total (interval Γ))) ≫ projection (interval Γ)
noncomputable def totalBox := SigmaConcat.bodyBox
  (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁)

theorem totalBox_first : OpenBox.sigmaFst (B := reindex B (liftSub A (bodyBase Γ)))
    (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁) = SigmaConcat.bodyBox p q := by
  have h := SigmaConcat.bodyBox_map (PropositionExtension.first B)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁)
  rw [totalPath_first, totalPath_first] at h
  exact h.symm

noncomputable def baseBody := (NativeConcat.square F hF p q).reindex (swapIntervals Γ)

theorem baseBody_fill : F.fill (bodyBase Γ) (pathBoundaryFace (Cofibration.bot Γ))
    (SigmaConcat.bodyBox p q) = baseBody F hF p q := by
  have h := congrArg (fun t => t.reindex (swapIntervals Γ)) (SigmaConcat.square_body F hF p q)
  exact h.symm

theorem totalBox_fills : (OpenBox.sigmaFst (B := reindex B (liftSub A (bodyBase Γ)))
    (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁)).Fills (baseBody F hF p q) := by
  rw [totalBox_first, ← baseBody_fill]
  exact hF.fills _ _ _

noncomputable def fieldBox := OpenBox.sigmaSnd
  (B := reindex B (liftSub A (bodyBase Γ)))
  (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁) (baseBody F hF p q)
  (totalBox_fills F hF B p q x y z P Q P₀ P₁ Q₀ Q₁)

noncomputable def dependentBox := pathFillingBox (𝟙 (total (interval Γ)))
  (Cofibration.bot Γ) (OpenBox.empty _ (initial F hF B p q x y P Q P₀ P₁ Q₀))



private theorem second_heq {α : Type u} {β : α → Type u} {s t : Sigma β}
    (h : s = t) : HEq s.2 t.2 := by cases h; rfl

theorem fieldBox_eq : fieldBox F hF B p q x y z P Q P₀ P₁ Q₀ Q₁ =
    dependentBox F hF B p q x y P Q P₀ P₁ Q₀ := by
  apply OpenBox.ext
  · apply PartialSection.ext
    intro w hw
    apply eq_of_heq
    have h := PartialSection.sigmaSnd_val
      (B := reindex B (liftSub A (bodyBase Γ)))
      (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁).tube (baseBody F hF p q)
      (totalBox_fills F hF B p q x y z P Q P₀ P₁ Q₀ Q₁).2 w hw
    apply h.trans
    have hw' : (pathBoundaryFace (Cofibration.bot Γ)).Full
        ((projection (interval (total (interval Γ)))).mapElements.obj w) := hw
    rcases (Cofibration.full_join _ _ _).mp hw' with hf | he
    · exact (Bool.false_ne_true hf).elim
    · rcases (Cofibration.full_join _ _ _).mp he with h₀ | h₁
      · have ht := bodyBox_tube_zero (liftSub (interval Γ) (𝟙 Γ)) (Cofibration.bot Γ)
          (OpenBox.empty _ (Term.map (NativeConcat.startIso (totalPath B q y z Q Q₀ Q₁)).inv
            (totalPath B p x y P P₀ P₁))) w hw h₀
        have hd := bodyBox_tube_zero (𝟙 (total (interval Γ))) (Cofibration.bot Γ)
          (OpenBox.empty _ (initial F hF B p q x y P Q P₀ P₁ Q₀)) w hw h₀
        have ht' := second_heq (eq_of_heq ht)
        exact ht'.trans ((Term.convert_val_heq (squareFamily_left F hF B p q).symm
          (x.reindex (projection (interval Γ)))
          ((projection (interval (total (interval Γ)))).mapElements.obj
            ((swapIntervals Γ).mapElements.obj w))).symm.trans hd.symm)
      · have ht := bodyBox_tube_one (liftSub (interval Γ) (𝟙 Γ)) (Cofibration.bot Γ)
          (OpenBox.empty _ (Term.map (NativeConcat.startIso (totalPath B q y z Q Q₀ Q₁)).inv
            (totalPath B p x y P P₀ P₁))) w hw h₁
        have hd := bodyBox_tube_one (𝟙 (total (interval Γ))) (Cofibration.bot Γ)
          (OpenBox.empty _ (initial F hF B p q x y P Q P₀ P₁ Q₀)) w hw h₁
        have ht' := second_heq (eq_of_heq ht)
        exact ht'.trans ((Term.convert_val_heq _ _ _).symm.trans hd.symm)
  · apply Term.ext
    intro w
    apply eq_of_heq
    have h := Term.sigmaSndOver_val
      (B := reindex (reindex B (liftSub A (bodyBase Γ)))
        (liftSub (reindex A (bodyBase Γ)) (endpointSub (total (interval Γ)) false)))
      (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁).base
      ((baseBody F hF p q).reindex (endpointSub (total (interval Γ)) false))
      (totalBox_fills F hF B p q x y z P Q P₀ P₁ Q₀ Q₁).1 w
    apply h.trans
    have hb := congrArg (fun t => t.val w) (SigmaConcat.bodyBox_base
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁))
    have hd : (dependentBox F hF B p q x y P Q P₀ P₁ Q₀).base = bottom F hF B p q P := by
      exact congrArg pathApp (Term.map_iso_roundtrip
        (pathReindexIso (squareFamily F hF B p q)
          (concatLeft F hF B p q x) (right F hF B p q Q) (endpointSub Γ false)).symm
        (pathLam (bottom F hF B p q P) (bottom_zero F hF B p q x P P₀)
          (bottom_one F hF B p q y P Q P₁ Q₀)))
    have hs := second_heq hb
    exact hs.trans (((Term.convert_val_heq (squareFamily_zero F hF B p q).symm P w).symm).trans
      (heq_of_eq (congrArg (fun t => t.val w) hd).symm))

noncomputable def filled := pathApp (squareLift (G.reindex (squareMap F hF p q))
  (hG.reindex _) (concatLeft F hF B p q x) (right F hF B p q Q)
  (initial F hF B p q x y P Q P₀ P₁ Q₀))

private theorem sum_fill {Ξ Ω : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (K : Filling X) (hK : K.Lawful) (L : Filling Y)
    (s : total (interval Ω) ⟶ Ξ) (φ : Cofibration Ω)
    (b : OpenBox (reindex (sigma X Y) s) φ) (a : Term (reindex X s))
    (ha : (OpenBox.sigmaFst (B := reindex Y (liftSub X s)) b).Fills a)
    (h : K.fill s φ (OpenBox.sigmaFst (B := reindex Y (liftSub X s)) b) = a) :
    (sigmaFilling K hK L).fill s φ b =
      sigmaIntro (B := reindex Y (liftSub X s)) a
        (L.fill (pair s a) φ (OpenBox.sigmaSnd (B := reindex Y (liftSub X s)) b a ha)) := by
  cases h
  rfl

theorem total_filled : NativeConcat.square (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) =
    sigmaIntro (B := reindex B (liftSub A
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
      (NativeConcat.square F hF p q) (filled F hF B G hG p q x y P Q P₀ P₁ Q₀) := by
  have ha := (congrArg (F.fill (bodyBase Γ) (pathBoundaryFace (Cofibration.bot Γ)))
    (totalBox_first B p q x y z P Q P₀ P₁ Q₀ Q₁)).trans (baseBody_fill F hF p q)
  have hs := sum_fill F hF G (bodyBase Γ) (pathBoundaryFace (Cofibration.bot Γ))
    (totalBox B p q x y z P Q P₀ P₁ Q₀ Q₁) (baseBody F hF p q)
    (totalBox_fills F hF B p q x y z P Q P₀ P₁ Q₀ Q₁) ha
  have hb := congrArg (G.fill (pair (bodyBase Γ) (baseBody F hF p q))
    (pathBoundaryFace (Cofibration.bot Γ))) (fieldBox_eq F hF B p q x y z P Q P₀ P₁ Q₀ Q₁)
  have hd := squareLift_body (G.reindex (squareMap F hF p q)) (hG.reindex _)
    (concatLeft F hF B p q x) (right F hF B p q Q)
    (initial F hF B p q x y P Q P₀ P₁ Q₀)
  rw [SigmaConcat.square_body]
  have hr := congrArg (fun t => t.reindex (swapIntervals Γ)) hs
  apply hr.trans
  apply Term.ext
  intro w
  apply Sigma.ext
  · rfl
  have hk := congrArg (fun t => t.val ((swapIntervals Γ).mapElements.obj w)) hb
  have hh := congrArg (fun t => t.val w) hd
  exact (heq_of_eq hk).trans (heq_of_eq hh.symm)

private theorem sigmaIntro_heq {Ξ : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    {a b : Term X} (hab : a = b) (s : Term (reindex Y (pair (𝟙 _) a)))
    (t : Term (reindex Y (pair (𝟙 _) b))) (h : HEq s t) :
    sigmaIntro (B := Y) a s = sigmaIntro (B := Y) b t := by
  cases hab
  cases eq_of_heq h
  rfl

theorem total_filled_top :
    (sigmaIntro (B := reindex B (liftSub A
      (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
      (NativeConcat.square F hF p q) (filled F hF B G hG p q x y P Q P₀ P₁ Q₀)).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    totalBody B (homogeneousConcat F hF p q) (composite F hF B G hG p q x y P Q P₀ P₁ Q₀) := by
  exact sigmaIntro_heq (Y := reindex B (liftSub A (projection (interval Γ))))
    (NativeConcat.square_one F hF p q)
    ((filled F hF B G hG p q x y P Q P₀ P₁ Q₀).reindex
      (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (composite F hF B G hG p q x y P Q P₀ P₁ Q₀)
    ((heq_of_eq (squareTop_body (G.reindex (squareMap F hF p q)) (hG.reindex _)
      (concatLeft F hF B p q x) (right F hF B p q Q)
      (initial F hF B p q x y P Q P₀ P₁ Q₀))).symm.trans (Term.convert_heq (squareFamily_one F hF B p q)
    (pathApp (squareTop (G.reindex (squareMap F hF p q)) (hG.reindex _)
      (concatLeft F hF B p q x) (right F hF B p q Q)
      (initial F hF B p q x y P Q P₀ P₁ Q₀)))).symm)

include hG Q₁ in
theorem total_composite_body : pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁)) =
    totalBody B (homogeneousConcat F hF p q)
      (composite F hF B G hG p q x y P Q P₀ P₁ Q₀)
      := by
  have ht := congrArg (fun t => Term.reindex t
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (total_filled F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁)
  apply (NativeConcat.square_one (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁)).symm.trans
  apply ht.trans
  exact total_filled_top F hF B G hG p q x y P Q P₀ P₁ Q₀

theorem eq_totalPath (t : Term (homogeneousPath (sigma A B) (sigmaIntro a x) (sigmaIntro b y)))
    (h : pathApp t = totalBody B p P) : t = totalPath B p x y P P₀ P₁ :=
  pathApp_injective h

include hG Q₁ in
theorem total_composite : homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) =
    totalPath B (homogeneousConcat F hF p q) x z
      (composite F hF B G hG p q x y P Q P₀ P₁ Q₀)
      (composite_zero F hF B G hG p q x y P Q P₀ P₁ Q₀)
      (composite_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁) := by
  exact eq_totalPath B (homogeneousConcat F hF p q) x z
    (composite F hF B G hG p q x y P Q P₀ P₁ Q₀)
    (composite_zero F hF B G hG p q x y P Q P₀ P₁ Q₀)
    (composite_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁)
    (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁))
    (total_composite_body F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁)

end SquareKit.Cubical.Presheaf.DependentPasting

namespace SquareKit.Cubical.Presheaf.DependentAssociativity.Sections
open CategoryTheory DependentPasting NativeTransportComposition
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

noncomputable def pq := composite F hF B G hG p q x y P Q P₀ P₁ Q₀
noncomputable def qr := composite F hF B G hG q r y z Q R Q₀ Q₁ R₀

include hG in
theorem pq_zero : Term.reindex (pq F hF B G hG p q x y P Q P₀ P₁ Q₀) (endpointSub Γ false) =
    Term.convert (line_zero B (homogeneousConcat F hF p q)).symm x :=
  composite_zero F hF B G hG p q x y P Q P₀ P₁ Q₀

include hG Q₁ in
theorem pq_one : Term.convert (line_one B (homogeneousConcat F hF p q))
    (Term.reindex (pq F hF B G hG p q x y P Q P₀ P₁ Q₀) (endpointSub Γ true)) = z :=
  composite_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁

include hG in
theorem qr_zero : Term.reindex (qr F hF B G hG q r y z Q R Q₀ Q₁ R₀) (endpointSub Γ false) =
    Term.convert (line_zero B (homogeneousConcat F hF q r)).symm y :=
  composite_zero F hF B G hG q r y z Q R Q₀ Q₁ R₀

include hG R₁ in
theorem qr_one : Term.convert (line_one B (homogeneousConcat F hF q r))
    (Term.reindex (qr F hF B G hG q r y z Q R Q₀ Q₁ R₀) (endpointSub Γ true)) = w :=
  composite_one F hF B G hG q r y z w Q R Q₀ Q₁ R₀ R₁

noncomputable def rightComposite := composite F hF B G hG p (homogeneousConcat F hF q r) x y P
  (qr F hF B G hG q r y z Q R Q₀ Q₁ R₀) P₀ P₁ (qr_zero F hF B G hG q r y z Q R Q₀ Q₁ R₀)
noncomputable def leftComposite := composite F hF B G hG (homogeneousConcat F hF p q) r x z
  (pq F hF B G hG p q x y P Q P₀ P₁ Q₀) R
  (pq_zero F hF B G hG p q x y P Q P₀ P₁ Q₀)
  (pq_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁) R₀

theorem base_eq : DependentAssociativity.baseSquare B F hF
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁) =
    NativeAssociativity.square F hF a p q r := by
  unfold DependentAssociativity.baseSquare
  rw [totalPath_first, totalPath_first, totalPath_first]
  rfl

private theorem component_face {Ξ Ω : Context.{u}} {X : Family Ξ} {Y : Family (total X)}
    (s : Term (sigma X Y)) (t : Term X) (h : t = sigmaFst s)
    (σ : Ω ⟶ Ξ) (a : Term (reindex X σ))
    (b : Term (reindex (reindex Y (liftSub X σ)) (pair (𝟙 _) a)))
    (hv : Term.reindex s σ = sigmaIntro a b) :
    HEq (Term.reindex (Term.sigmaSndOver s t h) σ) b := by
  cases h
  have hs : ∀ (v : Term (sigma (reindex X σ) (reindex Y (liftSub X σ))))
      (a : Term (reindex X σ))
      (b : Term (reindex (reindex Y (liftSub X σ)) (pair (𝟙 _) a))),
      v = sigmaIntro a b → HEq (sigmaSnd v) b := by
    intro v a b hv
    cases hv
    rfl
  exact hs (Term.reindex s σ) a b hv

noncomputable def cell : Term (reindex
    (reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (pair (𝟙 _) (NativeAssociativity.square F hF a p q r))) :=
  Term.sigmaSndOver (B := reindex B (liftSub A
    (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (DependentAssociativity.totalSquare B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))
    (NativeAssociativity.square F hF a p q r)
    ((base_eq F hF B p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁).symm.trans
      (DependentAssociativity.first B F hF G hG
        (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁)))

theorem cell_face {Δ : Context.{u}}
    (σ : Δ ⟶ total (interval (total (interval Γ))))
    (v : Term (reindex A (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (V : Term (reindex B (pair (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ)) v)))
    (hv : Term.reindex (DependentAssociativity.totalSquare B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁)) σ =
      sigmaIntro (B := reindex B (liftSub A
        (σ ≫ projection (interval (total (interval Γ))) ≫ projection (interval Γ)))) v V) :
    HEq (Term.reindex (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁) σ) V :=
  component_face (X := reindex A (projection (interval (total (interval Γ))) ≫ projection (interval Γ)))
    (Y := reindex B (liftSub A (projection (interval (total (interval Γ))) ≫ projection (interval Γ))))
    (DependentAssociativity.totalSquare B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))
    (NativeAssociativity.square F hF a p q r)
    ((base_eq F hF B p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁).symm.trans
      (DependentAssociativity.first B F hF G hG
        (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁)))
    σ v V hv

theorem cell_top_face (ε : Bool) (v : Term (homogeneousPath A a d)) (V : Term (line B v))
    (hv : Term.reindex (DependentAssociativity.totalSquare B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))
      (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) = totalBody B v V) :
    HEq (Term.reindex (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)
      (liftSub (interval (total (interval Γ))) (endpointSub Γ ε))) V :=
  cell_face F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁
    (liftSub (interval (total (interval Γ))) (endpointSub Γ ε)) (pathApp v) V hv

private theorem concat_right_body {Ξ : Context.{u}} {M : Family Ξ}
    (K : Filling M) (hK : K.Lawful) {a b c d : Term M}
    (p : Term (homogeneousPath M a b)) (q : Term (homogeneousPath M b c))
    (r : Term (homogeneousPath M c d)) (qr : Term (homogeneousPath M b d))
    (hqr : homogeneousConcat K hK q r = qr) (t : Term (reindex M (projection (interval Ξ))))
    (ht : pathApp (homogeneousConcat K hK p qr) = t) :
    pathApp (homogeneousConcat K hK p (homogeneousConcat K hK q r)) = t :=
  (congrArg (fun v => pathApp (homogeneousConcat K hK p v)) hqr).trans ht

private theorem concat_left_body {Ξ : Context.{u}} {M : Family Ξ}
    (K : Filling M) (hK : K.Lawful) {a b c d : Term M}
    (p : Term (homogeneousPath M a b)) (q : Term (homogeneousPath M b c))
    (r : Term (homogeneousPath M c d)) (pq : Term (homogeneousPath M a c))
    (hpq : homogeneousConcat K hK p q = pq) (t : Term (reindex M (projection (interval Ξ))))
    (ht : pathApp (homogeneousConcat K hK pq r) = t) :
    pathApp (homogeneousConcat K hK (homogeneousConcat K hK p q) r) = t :=
  (congrArg (fun v => pathApp (homogeneousConcat K hK v r)) hpq).trans ht

theorem right_body : pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁)
    (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
      (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))) =
    totalBody B (homogeneousConcat F hF p (homogeneousConcat F hF q r))
      (rightComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) := by
  have hi := total_composite F hF B G hG q r y z w Q R Q₀ Q₁ R₀ R₁
  have ho := total_composite_body F hF B G hG p (homogeneousConcat F hF q r) x y w P
    (qr F hF B G hG q r y z Q R Q₀ Q₁ R₀) P₀ P₁
    (qr_zero F hF B G hG q r y z Q R Q₀ Q₁ R₀)
    (qr_one F hF B G hG q r y z w Q R Q₀ Q₁ R₀ R₁)
  exact concat_right_body (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁)
    _ hi _ ho

theorem left_body : pathApp (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (homogeneousConcat (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁))
    (totalPath B r z w R R₀ R₁)) =
    totalBody B (homogeneousConcat F hF (homogeneousConcat F hF p q) r)
      (leftComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) := by
  have hi := total_composite F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁
  have ho := total_composite_body F hF B G hG (homogeneousConcat F hF p q) r x z w
    (pq F hF B G hG p q x y P Q P₀ P₁ Q₀) R
    (pq_zero F hF B G hG p q x y P Q P₀ P₁ Q₀)
    (pq_one F hF B G hG p q x y z P Q P₀ P₁ Q₀ Q₁) R₀ R₁
  exact concat_left_body (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁)
    _ hi _ ho

theorem total_zero : Term.reindex
    (DependentAssociativity.totalSquare B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)) =
    totalBody B (homogeneousConcat F hF p (homogeneousConcat F hF q r))
      (rightComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) :=
  (NativeAssociativity.square_zero (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (sigmaIntro a x) (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁)
    (totalPath B r z w R R₀ R₁)).trans
    (right_body F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)

theorem cell_zero : HEq (Term.reindex
    (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ false)))
    (rightComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) :=
  cell_top_face F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁ false
    (homogeneousConcat F hF p (homogeneousConcat F hF q r))
    (rightComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀)
    (total_zero F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)

theorem total_one : Term.reindex
    (DependentAssociativity.totalSquare B F hF G hG
      (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁) (totalPath B r z w R R₀ R₁))
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)) =
    totalBody B (homogeneousConcat F hF (homogeneousConcat F hF p q) r)
      (leftComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) :=
  (NativeAssociativity.square_one (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
    (sigmaIntro a x) (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁)
    (totalPath B r z w R R₀ R₁)).trans
    (left_body F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)

theorem cell_one : HEq (Term.reindex
    (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)
    (liftSub (interval (total (interval Γ))) (endpointSub Γ true)))
    (leftComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀) :=
  cell_top_face F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁ true
    (homogeneousConcat F hF (homogeneousConcat F hF p q) r)
    (leftComposite F hF B G hG p q r x y z P Q R P₀ P₁ Q₀ Q₁ R₀)
    (total_one F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)

theorem cell_left : HEq (Term.reindex
    (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)
    (endpointSub (total (interval Γ)) false)) (x.reindex (projection (interval Γ))) :=
  cell_face F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁
    (endpointSub (total (interval Γ)) false) (a.reindex (projection (interval Γ)))
    (x.reindex (projection (interval Γ)))
    (NativeAssociativity.square_left (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
      (sigmaIntro a x) (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁)
      (totalPath B r z w R R₀ R₁))

theorem cell_right : HEq (Term.reindex
    (cell F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁)
    (endpointSub (total (interval Γ)) true)) (w.reindex (projection (interval Γ))) :=
  cell_face F hF B G hG p q r x y z w P Q R P₀ P₁ Q₀ Q₁ R₀ R₁
    (endpointSub (total (interval Γ)) true) (d.reindex (projection (interval Γ)))
    (w.reindex (projection (interval Γ)))
    (NativeAssociativity.square_right (sigmaFilling F hF G) (sigmaFilling_lawful F hF G hG)
      (sigmaIntro a x) (totalPath B p x y P P₀ P₁) (totalPath B q y z Q Q₀ Q₁)
      (totalPath B r z w R R₀ R₁))

end SquareKit.Cubical.Presheaf.DependentAssociativity.Sections
