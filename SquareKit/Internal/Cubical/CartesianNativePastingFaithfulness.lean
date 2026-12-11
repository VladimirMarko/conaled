import SquareKit.Internal.Cubical.CartesianNativeFourCellPasting
import SquareKit.Internal.Cubical.CartesianHomotopyLevelTransport
import SquareKit.Internal.Cubical.CartesianIntervalTransport

/-! Reflection of higher paths through the actual four-cell pasting output.
The right-whiskering equivalence retains its chosen inverse and recovery laws. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Cartesian.NativePastingFaithfulness
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c : Term A} (q : Term (homogeneousPath A b c))
def line : Family (total (interval Γ)) :=
  homogeneousPath (intervalCoefficient A) (Term.reindex a (projection (interval Γ))) (pathApp q)
def startIso : reindex (line (a := a) q) (endpointSub Γ false) ≅ homogeneousPath A a b :=
  EquivalenceFamilies.homogeneousReindexIso _ _ _ (endpointSub Γ false) ≪≫
    PathMapCoherence.endpointIso rfl (pathApp_zero q)
def finishIso : reindex (line (a := a) q) (endpointSub Γ true) ≅ homogeneousPath A a c :=
  EquivalenceFamilies.homogeneousReindexIso _ _ _ (endpointSub Γ true) ≪≫
    PathMapCoherence.endpointIso rfl (pathApp_one q)
noncomputable def squareLine (p : Term (homogeneousPath A a b)) : Term (line (a := a) q) :=
  SquareOutputComparison.line (Term.reindex a (projection (interval Γ))) (pathApp q)
    (DependentPasting.square F p q)
    (NativeSquare.fill_left F hF false _ _ _ _ _) (NativeSquare.fill_right F hF false _ _ _ _ _)
theorem squareLine_start (p : Term (homogeneousPath A a b)) :
    Term.map (startIso q).hom (Term.reindex (squareLine F hF q p) (endpointSub Γ false)) = p := by
  apply pathApp_injective
  exact NativeSquare.fill_source F hF false _ _ _ _ _
theorem squareLine_finish (p : Term (homogeneousPath A a b)) :
    Term.map (finishIso q).hom (Term.reindex (squareLine F hF q p) (endpointSub Γ true)) =
      homogeneousConcat F hF p q := by
  apply pathApp_injective
  rfl
def lineIso {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    reindex (line (a := a) q) (intervalSub σ) ≅ line (a := Term.reindex a σ) (homogeneousReindex q σ) :=
  EquivalenceFamilies.homogeneousReindexIso _ _ _ (intervalSub σ) ≪≫
    PathMapCoherence.endpointIso rfl (pathApp_reindex q σ).symm
noncomputable def chosenSection : Term (reindex (pi (interval Γ) (line (a := a) q))
    (projection (homogeneousPath A a b))) :=
  let σ := projection (homogeneousPath A a b)
  let p := Term.map (EquivalenceFamilies.homogeneousReindexIso A a b σ).hom (generic (homogeneousPath A a b))
  Term.map (piReindexIso (interval Γ) (line (a := a) q) σ).inv
    (lam (Term.map (lineIso q σ).inv
      (squareLine (F.reindex σ) (hF.reindex _) (homogeneousReindex q σ) p)))
noncomputable def sectionMap : homogeneousPath A a b ⟶ pi (interval Γ) (line (a := a) q) :=
  IntervalTransport.mapOfSection (chosenSection F hF q)
theorem evaluate_reindexed {Ξ Δ : Context.{u}} {B : Family (total (interval Ξ))}
    (σ : Δ ⟶ Ξ) (r : Term (interval Ξ)) (t : Term (reindex B (intervalSub σ))) :
    Term.map (Functor.whiskerLeft σ.mapElements (IntervalTransport.evaluate (A := B) r))
      (Term.map (piReindexIso (interval Ξ) B σ).inv (lam t)) =
    Term.reindex t (graph (Term.reindex r σ)) := by
  apply Term.ext
  intro x
  exact piInverseValue_map (A := interval Ξ) (B := B) σ
    ((lam t).val x) (𝟙 x) ((Term.reindex r σ).val x)
theorem start_natural {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (startIso (a := a) q).hom ≫
      (EquivalenceFamilies.homogeneousReindexIso A a b σ).hom =
    Functor.whiskerLeft (endpointSub Δ false).mapElements (lineIso (a := a) q σ).hom ≫
      (startIso (homogeneousReindex q σ)).hom := by
  ext x p
  apply Subtype.ext
  apply PiElement.ext
  intro y f r
  rfl
theorem finish_natural {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (finishIso (a := a) q).hom ≫
      (EquivalenceFamilies.homogeneousReindexIso A a c σ).hom =
    Functor.whiskerLeft (endpointSub Δ true).mapElements (lineIso (a := a) q σ).hom ≫
      (finishIso (homogeneousReindex q σ)).hom := by
  ext x p
  apply Subtype.ext
  apply PiElement.ext
  intro y f r
  rfl
theorem map_eq_of_generic {Ξ : Context.{u}} {B C : Family Ξ} (f g : B ⟶ C)
    (h : Term.map (Functor.whiskerLeft (projection B).mapElements f) (generic B) =
      Term.map (Functor.whiskerLeft (projection B).mapElements g) (generic B)) : f = g := by
  ext x b
  exact congrArg (fun t => t.val (extendObj B x b)) h
set_option backward.isDefEq.respectTransparency false in
theorem section_start : sectionMap F hF (a := a) q ≫
    IntervalTransport.evaluate (endpoint Γ false) ≫ (startIso q).hom = 𝟙 _ := by
  apply map_eq_of_generic
  let σ := projection (homogeneousPath A a b)
  let I := EquivalenceFamilies.homogeneousReindexIso A a b σ
  let p := Term.map I.hom (generic (homogeneousPath A a b))
  let U := squareLine (F.reindex σ) (hF.reindex _) (homogeneousReindex q σ) p
  let T := Term.map (lineIso q σ).inv U
  change Term.map (Functor.whiskerLeft σ.mapElements (startIso q).hom)
    (Term.map (Functor.whiskerLeft σ.mapElements (IntervalTransport.evaluate (endpoint Γ false)))
      (Term.map (piReindexIso (interval Γ) (line (a := a) q) σ).inv (lam T))) = _
  rw [evaluate_reindexed]
  apply Term.map_injective_of_iso I
  change Term.map (Functor.whiskerLeft σ.mapElements (startIso q).hom ≫ I.hom)
    (Term.reindex T (endpointSub _ false)) = p
  rw [start_natural]
  have h := congrArg (fun t => Term.map (startIso (a := Term.reindex a σ) (homogeneousReindex q σ)).hom
    (Term.reindex t (endpointSub _ false))) (Term.map_iso_roundtrip (lineIso q σ).symm U)
  exact h.trans (squareLine_start (F.reindex σ) (hF.reindex _) (homogeneousReindex q σ) p)
set_option backward.isDefEq.respectTransparency false in
theorem section_finish : sectionMap F hF (a := a) q ≫
    IntervalTransport.evaluate (endpoint Γ true) ≫ (finishIso q).hom = NativeWhiskering.rightMap F hF q := by
  apply map_eq_of_generic
  let σ := projection (homogeneousPath A a b)
  let I := EquivalenceFamilies.homogeneousReindexIso A a b σ
  let J := EquivalenceFamilies.homogeneousReindexIso A a c σ
  let p := Term.map I.hom (generic (homogeneousPath A a b))
  let U := squareLine (F.reindex σ) (hF.reindex _) (homogeneousReindex q σ) p
  let T := Term.map (lineIso q σ).inv U
  change Term.map (Functor.whiskerLeft σ.mapElements (finishIso q).hom)
    (Term.map (Functor.whiskerLeft σ.mapElements (IntervalTransport.evaluate (endpoint Γ true)))
      (Term.map (piReindexIso (interval Γ) (line (a := a) q) σ).inv (lam T))) = _
  rw [evaluate_reindexed]
  apply Term.map_injective_of_iso J
  change Term.map (Functor.whiskerLeft σ.mapElements (finishIso q).hom ≫ J.hom)
    (Term.reindex T (endpointSub _ true)) =
    Term.map J.hom (Term.map J.inv (homogeneousConcat (F.reindex σ) (hF.reindex _) p (homogeneousReindex q σ)))
  rw [finish_natural]
  have h := congrArg (fun t => Term.map (finishIso (a := Term.reindex a σ) (homogeneousReindex q σ)).hom
    (Term.reindex t (endpointSub _ true))) (Term.map_iso_roundtrip (lineIso q σ).symm U)
  exact (h.trans (squareLine_finish (F.reindex σ) (hF.reindex _) (homogeneousReindex q σ) p)).trans
    (Term.map_iso_roundtrip J.symm _).symm
noncomputable def lineFilling : Filling (line (a := a) q) :=
  pathFilling ((F.reindex (projection (interval Γ))).reindex (projection (interval (total (interval Γ)))))
    ((hF.reindex _).reindex _) (Term.reindex a (projection (interval Γ))) (pathApp q)
theorem lineFilling_lawful : (lineFilling F hF (a := a) q).Lawful :=
  pathFilling_lawful _ ((hF.reindex _).reindex _) _ _
set_option backward.isDefEq.respectTransparency false in
noncomputable def rightMapEquivalence : HomotopyEquivalence (NativeWhiskering.rightMap F hF (a := a) q) := by
  let K := lineFilling F hF (a := a) q
  have hK : K.Lawful := lineFilling_lawful F hF q
  let j := (startIso (a := a) q).hom ≫ sectionMap F hF q
  have hj : j ≫ IntervalTransport.evaluate (endpoint Γ false) = 𝟙 _ := by
    have hs : sectionMap F hF q ≫ IntervalTransport.evaluate (endpoint Γ false) = (startIso q).inv :=
      ((startIso q).comp_hom_eq_id).mp (by simpa only [Category.assoc] using section_start (a := a) F hF q)
    change ((startIso q).hom ≫ sectionMap F hF q) ≫ _ = _
    rw [Category.assoc, hs]
    exact (startIso q).hom_inv_id
  let E := (IntervalTransport.evaluationLifting K hK (endpoint Γ false)).sectionEquivalence j hj
    (K.reindex (endpointSub Γ false)) (hK.reindex _)
  let D := E.comp (IntervalTransport.evaluationEquivalence K hK (endpoint Γ true))
    (K.reindex (endpointSub Γ false)) (hK.reindex _)
    (intervalPiFilling K) (intervalPiFilling_lawful K hK)
    (K.reindex (endpointSub Γ true)) (hK.reindex _)
  have he : (startIso q).inv ≫ (j ≫ IntervalTransport.evaluate (endpoint Γ true)) ≫ (finishIso q).hom =
      NativeWhiskering.rightMap F hF q := by
    change (startIso q).inv ≫ (((startIso q).hom ≫ sectionMap F hF q) ≫ _) ≫ _ = _
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using section_finish (a := a) F hF q
  exact he ▸ D.conjugateIso (startIso q).symm (finishIso q)
attribute [local irreducible] HomotopyEquivalence.selectedInverse homogeneousConcat
noncomputable def reflect {Ξ : Context.{u}} {X Y : Family Ξ} (f : X ⟶ Y)
    (E : HomotopyEquivalence f) (K : Filling X) (hK : K.Lawful) (x y : Term X)
    (H : Term (homogeneousPath Y (Term.map f x) (Term.map f y))) :
    Term (homogeneousPath X x y) := by
  let left := E.chosenLeftInverse K hK E.selectedInverse
    (by
      unfold HomotopyEquivalence.selectedInverse
      exact Homotopy.fiberPath (Functor.whiskerLeft (projection Y).mapElements f) (generic Y) E.fibers.center)
  let Lx : Term (homogeneousPath X (Term.map E.selectedInverse (Term.map f x)) x) :=
    homogeneousReindex left (pair (𝟙 Ξ) x)
  let Ly : Term (homogeneousPath X (Term.map E.selectedInverse (Term.map f y)) y) :=
    homogeneousReindex left (pair (𝟙 Ξ) y)
  exact homogeneousConcat K hK (homogeneousReverse K hK Lx)
    (homogeneousConcat K hK (homogeneousPathMap E.selectedInverse H) Ly)
set_option backward.isDefEq.respectTransparency false in
noncomputable def cancelRight (p p' : Term (homogeneousPath A a b))
    (H : Term (homogeneousPath (homogeneousPath A a c)
      (homogeneousConcat F hF p q) (homogeneousConcat F hF p' q))) :
    Term (homogeneousPath (homogeneousPath A a b) p p') :=
  reflect (NativeWhiskering.rightMap F hF q) (rightMapEquivalence F hF q)
    (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
    (pathFilling_lawful _ (hF.reindex _) _ _) p p'
    (Term.convert (congrArg₂ (homogeneousPath (homogeneousPath A a c))
      (NativeWhiskering.rightMap_apply F hF p q).symm
      (NativeWhiskering.rightMap_apply F hF p' q).symm) H)
noncomputable def whiskerMap (p p' : Term (homogeneousPath A a b)) :=
  HomotopyLevels.pathMap (NativeWhiskering.rightMap F hF q) p p' ≫
    (eqToIso (congrArg₂ (homogeneousPath (homogeneousPath A a c))
      (NativeWhiskering.rightMap_apply F hF p q)
      (NativeWhiskering.rightMap_apply F hF p' q))).hom
noncomputable def whiskerEquivalence (p p' : Term (homogeneousPath A a b)) :
    HomotopyEquivalence (whiskerMap F hF q p p') :=
  (HomotopyLevels.pathMapEquivalence _ (rightMapEquivalence F hF q)
    (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
    (pathFilling_lawful _ (hF.reindex _) _ _)
    (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a c)
    (pathFilling_lawful _ (hF.reindex _) _ _) p p').conjugateIso (Iso.refl _)
      (eqToIso (congrArg₂ (homogeneousPath (homogeneousPath A a c))
        (NativeWhiskering.rightMap_apply F hF p q)
        (NativeWhiskering.rightMap_apply F hF p' q)))
theorem map_cast {Ξ : Context.{u}} {X Y : Family Ξ} (e : X = Y) (t : Term X) :
    Term.map (eqToIso e).hom t = Term.convert e t := by
  cases e
  rfl
attribute [local irreducible] NativeWhiskering.rightMap
theorem whiskerMap_apply {p p' : Term (homogeneousPath A a b)}
    (H : Term (homogeneousPath (homogeneousPath A a b) p p')) :
    Term.map (whiskerMap F hF q p p') H = NativeWhiskering.right F hF H q := by
  have h : Term.map (HomotopyLevels.pathMap (NativeWhiskering.rightMap F hF q) p p') H =
      homogeneousPathMap (NativeWhiskering.rightMap F hF q) H := by
    apply pathApp_injective
    rfl
  unfold whiskerMap NativeWhiskering.right
  change Term.map (eqToIso (congrArg₂ (homogeneousPath (homogeneousPath A a c))
    (NativeWhiskering.rightMap_apply F hF p q) (NativeWhiskering.rightMap_apply F hF p' q))).hom
    (Term.map (HomotopyLevels.pathMap (NativeWhiskering.rightMap F hF q) p p') H) = _
  rw [h]
  exact map_cast _ _
set_option backward.isDefEq.respectTransparency false in
noncomputable def cancelWhisker {p p' : Term (homogeneousPath A a b)}
    (H H' : Term (homogeneousPath (homogeneousPath A a b) p p'))
    (W : Term (homogeneousPath _ (NativeWhiskering.right F hF H q)
      (NativeWhiskering.right F hF H' q))) :
    Term (homogeneousPath _ H H') := by
  let K := pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b
  have hK : K.Lawful := pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a b
  let L := pathFilling (K.reindex (projection (interval Γ))) (hK.reindex _) p p'
  have hL : L.Lawful := pathFilling_lawful (K.reindex (projection (interval Γ))) (hK.reindex _) p p'
  exact reflect (whiskerMap F hF q p p') (whiskerEquivalence F hF q p p') L hL H H'
    (Term.convert (congrArg₂ (homogeneousPath _)
      (whiskerMap_apply F hF q H).symm (whiskerMap_apply F hF q H').symm) W)
attribute [local irreducible] NativeWhiskering.right NativeWhiskering.left NativeAssociativity.associator homogeneousReverse
noncomputable def cancelSuffix {Ξ : Context.{u}} {X : Family Ξ}
    (K : Filling X) (hK : K.Lawful) {v₀ v₁ v₂ v₃ v₄ : Term X}
    (c₁ c₁' : Term (homogeneousPath X v₀ v₁))
    (c₂ : Term (homogeneousPath X v₁ v₂))
    (c₃ : Term (homogeneousPath X v₂ v₃))
    (c₄ : Term (homogeneousPath X v₃ v₄))
    (W : Term (homogeneousPath (homogeneousPath X v₀ v₄)
      (homogeneousConcat K hK (homogeneousConcat K hK (homogeneousConcat K hK c₁ c₂) c₃) c₄)
      (homogeneousConcat K hK (homogeneousConcat K hK (homogeneousConcat K hK c₁' c₂) c₃) c₄))) :
    Term (homogeneousPath (homogeneousPath X v₀ v₁) c₁ c₁') :=
  cancelRight K hK c₂ c₁ c₁' (cancelRight K hK c₃
    (homogeneousConcat K hK c₁ c₂) (homogeneousConcat K hK c₁' c₂)
    (cancelRight K hK c₄
      (homogeneousConcat K hK (homogeneousConcat K hK c₁ c₂) c₃)
      (homogeneousConcat K hK (homogeneousConcat K hK c₁' c₂) c₃) W))
noncomputable def reflectWhiskeredSuffix
    {p p' : Term (homogeneousPath A a b)}
    (H H' : Term (homogeneousPath (homogeneousPath A a b) p p'))
    {v₂ v₃ v₄ : Term (homogeneousPath A a c)}
    (c₂ : Term (homogeneousPath (homogeneousPath A a c) (homogeneousConcat F hF p' q) v₂))
    (c₃ : Term (homogeneousPath (homogeneousPath A a c) v₂ v₃))
    (c₄ : Term (homogeneousPath (homogeneousPath A a c) v₃ v₄)) :=
  let K := pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a c
  let hK := pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a c
  fun (W : Term (homogeneousPath (homogeneousPath (homogeneousPath A a c)
      (homogeneousConcat F hF p q) v₄)
    (homogeneousConcat K hK (homogeneousConcat K hK
      (homogeneousConcat K hK (NativeWhiskering.right F hF H q) c₂) c₃) c₄)
    (homogeneousConcat K hK (homogeneousConcat K hK
      (homogeneousConcat K hK (NativeWhiskering.right F hF H' q) c₂) c₃) c₄))) =>
  cancelWhisker F hF q H H' (cancelSuffix K hK
    (NativeWhiskering.right F hF H q) (NativeWhiskering.right F hF H' q) c₂ c₃ c₄ W)
attribute [local irreducible] NativeFourCellPasting.paste pathFilling cancelSuffix cancelRight cancelWhisker
  homogeneousPathMap pathLam pathApp
noncomputable def reflectPaste {d : Term A}
    {p₀ p₁ : Term (homogeneousPath A a b)} {q₀ q₁ : Term (homogeneousPath A b c)}
    (H H' : Term (homogeneousPath (homogeneousPath A a b) p₀ p₁))
    (N : Term (homogeneousPath (homogeneousPath A b c) q₀ q₁))
    (r : Term (homogeneousPath A c d))
    (W : Term (homogeneousPath (homogeneousPath (homogeneousPath A a d)
      (homogeneousConcat F hF p₀ (homogeneousConcat F hF q₀ r))
      (homogeneousConcat F hF p₁ (homogeneousConcat F hF q₁ r))) (NativeFourCellPasting.paste F hF H N r)
      (NativeFourCellPasting.paste F hF H' N r))) : Term (homogeneousPath _ H H') := by
  exact reflectWhiskeredSuffix F hF (homogeneousConcat F hF q₀ r) H H'
    (NativeAssociativity.associator F hF p₁ q₀ r)
    (NativeWhiskering.right F hF (NativeWhiskering.left F hF p₁ N) r)
    (homogeneousReverse
      (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a d)
      (pathFilling_lawful (F.reindex (projection (interval Γ))) (hF.reindex _) a d)
      (NativeAssociativity.associator F hF p₁ q₁ r))
    (by unfold NativeFourCellPasting.paste at W; exact W)
end SquareKit.Cubical.Cartesian.NativePastingFaithfulness
