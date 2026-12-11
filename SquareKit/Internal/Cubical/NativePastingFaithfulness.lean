import SquareKit.Internal.Cubical.NativeFourCellPasting
import SquareKit.Internal.Cubical.HomotopyLevelTransport
import SquareKit.Internal.Cubical.SelectedIntervalTransportSubstitution
import SquareKit.Internal.Cubical.NativeStructureCoherence

/-! Reflection of higher paths through the actual four-cell pasting output.
The right-whiskering equivalence retains its chosen inverse and recovery laws. -/
set_option autoImplicit false
set_option warningAsError true

namespace SquareKit.Cubical.Presheaf.NativePastingFaithfulness
open CategoryTheory
universe u
variable {Γ : Context.{u}} {A : Family Γ} (F : Filling A) (hF : F.Lawful)
    {a b c : Term A} (q : Term (homogeneousPath A b c))
noncomputable def concatMap : homogeneousPath A a b ⟶ homogeneousPath A a c :=
  (NativeConcat.startIso q).inv ≫ IntervalTransport.map (NativeConcat.filling q F hF) ≫
    (NativeConcat.finishIso q).hom
noncomputable def concatEquivalence : HomotopyEquivalence (concatMap F hF (a := a) q) :=
  (IntervalTransport.equivalence (NativeConcat.filling q F hF)
    (pathFilling_lawful _ (hF.reindex _) _ _)).conjugateIso
    (NativeConcat.startIso q).symm (NativeConcat.finishIso q)
theorem concatMap_apply (p : Term (homogeneousPath A a b)) :
    Term.map (concatMap F hF q) p = homogeneousConcat F hF p q := rfl
theorem castPath_val {Ξ : Context.{u}} {X : Family Ξ} {a b c : Term X}
    (h : b = c) (x : Ξ.Elements) (p : (homogeneousPath X a b).obj x) :
    ((eqToIso (congrArg (homogeneousPath X a) h)).hom.app x p).val = p.val := by
  cases h
  rfl
theorem startIso_value (x : Γ.Elements)
    (p : (reindex (NativeConcat.line (a := a) q) (endpointSub Γ false)).obj x)
    {y : Γ.Elements} (f : x ⟶ y) (r : (interval Γ).obj y) :
    ((NativeConcat.startIso q).hom.app x p).val.val f r =
      p.val.val ((endpointSub Γ false).mapElements.map f) r := by
  change ((eqToIso (congrArg (homogeneousPath A a) (pathApp_zero q))).hom.app x _).val.val f r = _
  exact congrArg (fun w => w.val f r) (castPath_val (pathApp_zero q) x _)
theorem finishIso_value (x : Γ.Elements)
    (p : (reindex (NativeConcat.line (a := a) q) (endpointSub Γ true)).obj x)
    {y : Γ.Elements} (f : x ⟶ y) (r : (interval Γ).obj y) :
    ((NativeConcat.finishIso q).hom.app x p).val.val f r =
      p.val.val ((endpointSub Γ true).mapElements.map f) r := by
  change ((eqToIso (congrArg (homogeneousPath A a) (pathApp_one q))).hom.app x _).val.val f r = _
  exact congrArg (fun w => w.val f r) (castPath_val (pathApp_one q) x _)
theorem start_natural {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (NativeConcat.startIso (a := a) q).hom ≫
      (EquivalenceFamilies.homogeneousReindexIso A a b σ).hom =
    Functor.whiskerLeft (endpointSub Δ false).mapElements (NativeConcat.lineIso (a := a) q σ).hom ≫
      (NativeConcat.startIso (homogeneousReindex q σ)).hom := by
  ext x p
  apply Subtype.ext
  apply PiElement.ext
  intro y f r
  change ((NativeConcat.startIso q).hom.app (σ.mapElements.obj x) p).val.val (σ.mapElements.map f) r =
    ((NativeConcat.startIso (homogeneousReindex q σ)).hom.app x _).val.val f r
  exact (startIso_value q _ p (σ.mapElements.map f) r).trans
    (startIso_value (homogeneousReindex q σ) x
      ((NativeConcat.lineIso (a := a) q σ).hom.app ((endpointSub Δ false).mapElements.obj x) p) f r).symm
theorem finish_natural {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (NativeConcat.finishIso (a := a) q).hom ≫
      (EquivalenceFamilies.homogeneousReindexIso A a c σ).hom =
    Functor.whiskerLeft (endpointSub Δ true).mapElements (NativeConcat.lineIso (a := a) q σ).hom ≫
      (NativeConcat.finishIso (homogeneousReindex q σ)).hom := by
  ext x p
  apply Subtype.ext
  apply PiElement.ext
  intro y f r
  change ((NativeConcat.finishIso q).hom.app (σ.mapElements.obj x) p).val.val (σ.mapElements.map f) r =
    ((NativeConcat.finishIso (homogeneousReindex q σ)).hom.app x _).val.val f r
  exact (finishIso_value q _ p (σ.mapElements.map f) r).trans
    (finishIso_value (homogeneousReindex q σ) x
      ((NativeConcat.lineIso (a := a) q σ).hom.app ((endpointSub Δ true).mapElements.obj x) p) f r).symm
theorem compose_transport {C : Type*} [Category C]
    {X₀ X₁ Y₀ Y₁ P Q R S : C}
    (s : X₀ ≅ P) (t : X₁ ≅ Q) (s' : Y₀ ≅ R) (t' : Y₁ ≅ S)
    (m : X₀ ⟶ X₁) (n : Y₀ ⟶ Y₁) (e₀ : X₀ ⟶ Y₀) (e₁ : X₁ ⟶ Y₁)
    (i : P ⟶ R) (j : Q ⟶ S)
    (hs : s.hom ≫ i = e₀ ≫ s'.hom) (ht : t.hom ≫ j = e₁ ≫ t'.hom)
    (hm : m ≫ e₁ = e₀ ≫ n) :
    (s.inv ≫ m ≫ t.hom) ≫ j = i ≫ s'.inv ≫ n ≫ t'.hom := by
  have hi : s.inv ≫ e₀ = i ≫ s'.inv := by
    apply (s.inv_comp_eq).2
    rw [← Category.assoc]
    exact (s'.eq_comp_inv).2 hs.symm
  calc
    _ = s.inv ≫ m ≫ (t.hom ≫ j) := by simp only [Category.assoc]
    _ = s.inv ≫ (m ≫ e₁) ≫ t'.hom := by rw [ht]; simp only [Category.assoc]
    _ = (s.inv ≫ e₀) ≫ n ≫ t'.hom := by rw [hm]; simp only [Category.assoc]
    _ = _ := by rw [hi]; simp only [Category.assoc]
theorem concatMap_natural {Δ : Context.{u}} (σ : Δ ⟶ Γ) :
    Functor.whiskerLeft σ.mapElements (concatMap F hF (a := a) q) ≫
      (EquivalenceFamilies.homogeneousReindexIso A a c σ).hom =
    (EquivalenceFamilies.homogeneousReindexIso A a b σ).hom ≫
      concatMap (F.reindex σ) (hF.reindex _) (homogeneousReindex q σ) := by
  let K := NativeConcat.filling (a := a) q F hF
  have hK : K.Lawful := pathFilling_lawful _ (hF.reindex _) _ _
  let e := NativeConcat.lineIso (a := a) q σ
  let e₀ := SelectedIntervalTransport.atEndpoint e false
  let e₁ := SelectedIntervalTransport.atEndpoint e true
  let s := Functor.isoWhiskerLeft σ.mapElements (NativeConcat.startIso (a := a) q)
  let s' := NativeConcat.startIso (a := a.reindex σ) (homogeneousReindex q σ)
  let t' := NativeConcat.finishIso (a := a.reindex σ) (homogeneousReindex q σ)
  let I := EquivalenceFamilies.homogeneousReindexIso A a b σ
  have hm : Functor.whiskerLeft σ.mapElements (IntervalTransport.map K) ≫ e₁.hom =
      e₀.hom ≫ IntervalTransport.map (NativeConcat.filling (homogeneousReindex q σ) (F.reindex σ) (hF.reindex _)) :=
    (congrArg (fun m => m ≫ e₁.hom) (IntervalTransport.map_reindex K hK σ).symm).trans
      ((SelectedIntervalTransport.map_commute e (K.reindex (liftSub (interval Γ) σ)) (hK.reindex _)).trans
        (congrArg (fun L => e₀.hom ≫ IntervalTransport.map L) (NativeConcat.filling_reindex (a := a) F hF q σ)))
  exact compose_transport s
    (Functor.isoWhiskerLeft σ.mapElements (NativeConcat.finishIso (a := a) q))
    s' t' (Functor.whiskerLeft σ.mapElements (IntervalTransport.map K))
    (IntervalTransport.map (NativeConcat.filling (homogeneousReindex q σ) (F.reindex σ) (hF.reindex _)))
    e₀.hom e₁.hom I.hom (EquivalenceFamilies.homogeneousReindexIso A a c σ).hom
    (start_natural q σ) (finish_natural q σ) hm
theorem rightMap_eq : NativeWhiskering.rightMap F hF (a := a) q = concatMap F hF q := by
  let π := projection (homogeneousPath A a b)
  let I := EquivalenceFamilies.homogeneousReindexIso A a b π
  let J := EquivalenceFamilies.homogeneousReindexIso A a c π
  have h := congrArg (fun m => Term.map m (generic (homogeneousPath A a b)))
    (concatMap_natural (a := a) F hF q π)
  have hs : NativeWhiskering.rightSection F hF (a := a) q =
      Term.map (Functor.whiskerLeft π.mapElements (concatMap F hF q))
        (generic (homogeneousPath A a b)) := by
    apply Term.map_injective_of_iso J
    change Term.map J.hom (Term.map J.inv
      (Term.map (concatMap (F.reindex π) (hF.reindex _) (homogeneousReindex q π))
        (Term.map I.hom (generic (homogeneousPath A a b))))) = _
    exact (Term.map_iso_roundtrip J.symm _).trans h.symm
  exact (congrArg (fun t => EquivalenceFamilies.decodeMap (lam t)) hs).trans
    (EquivalenceFamilies.decode_encodeMap (concatMap F hF q))
noncomputable def rightMapEquivalence :
    HomotopyEquivalence (NativeWhiskering.rightMap F hF (a := a) q) :=
  (rightMap_eq F hF q).symm ▸ concatEquivalence F hF q
attribute [local irreducible] HomotopyEquivalence.selectedInverse HomotopyEquivalence.selectedLeft homogeneousConcat
noncomputable def reflect {Ξ : Context.{u}} {X Y : Family Ξ} (f : X ⟶ Y)
    (E : HomotopyEquivalence f) (K : Filling X) (hK : K.Lawful) (x y : Term X)
    (H : Term (homogeneousPath Y (Term.map f x) (Term.map f y))) :
    Term (homogeneousPath X x y) := by
  let Lx : Term (homogeneousPath X (Term.map E.selectedInverse (Term.map f x)) x) :=
    homogeneousReindex E.selectedLeft (pair (𝟙 Ξ) x)
  let Ly : Term (homogeneousPath X (Term.map E.selectedInverse (Term.map f y)) y) :=
    homogeneousReindex E.selectedLeft (pair (𝟙 Ξ) y)
  exact homogeneousConcat K hK (homogeneousReverse Lx)
    (homogeneousConcat K hK (homogeneousPathMap E.selectedInverse H) Ly)
noncomputable def cancelRight (p p' : Term (homogeneousPath A a b))
    (H : Term (homogeneousPath (homogeneousPath A a c)
      (homogeneousConcat F hF p q) (homogeneousConcat F hF p' q))) :
    Term (homogeneousPath (homogeneousPath A a b) p p') :=
  reflect (concatMap F hF q) (concatEquivalence F hF q)
    (pathFilling (F.reindex (projection (interval Γ))) (hF.reindex _) a b)
    (pathFilling_lawful _ (hF.reindex _) _ _) p p'
    (by simpa only [concatMap_apply] using H)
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
    (by simpa only [whiskerMap_apply] using W)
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
  NativeConcat.finishIso homogeneousPathMap pathLam pathApp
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
    (NativeAssociativity.associator F hF a p₁ q₀ r)
    (NativeWhiskering.right F hF (NativeWhiskering.left F hF p₁ N) r)
    (homogeneousReverse (NativeAssociativity.associator F hF a p₁ q₁ r))
    (by unfold NativeFourCellPasting.paste at W; exact W)
end SquareKit.Cubical.Presheaf.NativePastingFaithfulness
