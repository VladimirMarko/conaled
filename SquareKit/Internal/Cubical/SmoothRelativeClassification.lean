import SquareKit.Internal.Cubical.SmoothRealignment

/-! Transport relative classification to arbitrary small displays. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Realign
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection Charts IndexedTree Decoding
universe u
variable {Ξ Ω : Large.{u}} (D : FilledOn Ξ) (j : Ω ⟶ Ξ)

abbrev codeSpace := presentation.functor.obj (extension (decoding underlying.{u}))
theorem extend [Mono j] (c : Ω ⟶ filledSystem.codes)
    (m : big (extension (tySub (decoding underlying) c)) ⟶
      big (extension (D.family ⋙ uliftFunctor.{u+1, u})))
    (q : IsPullback m (bigDisplay (along allFilled c).family) (bigDisplay D.family)
      (presentation.functor.map j))
    (h : Composition.pull D.lawful q = (along allFilled c).comp) :
    ∃ (d : big Ξ ⟶ baseCodes)
      (n : big (extension (D.family ⋙ uliftFunctor.{u+1, u})) ⟶ codeSpace)
      (b : IsPullback n (bigDisplay D.family) decoderMap d),
      presentation.functor.map j ≫ d = presentation.functor.map c ∧
      m ≫ n = presentation.functor.map (lift (decoding underlying) c) ∧
      Composition.pull composition_lawful b = D.comp := by
  let v := presentation.functor.preimage m
  have p : IsPullback v (p (tySub (decoding underlying) c)) (p (D.family ⋙ uliftFunctor.{u+1, u})) j := by
    apply IsPullback.of_map_of_faithful presentation.functor
    unfold v
    rw [presentation.functor.map_preimage]
    exact q
  have r := (comp_pull_eq (p.map presentation.functor) q D.lawful
    (presentation.functor.map_preimage m) rfl).trans h
  obtain ⟨d, n, b, k, l, f⟩ := aligned D j c v p r
  refine ⟨_, _, b, ?_, ?_, f⟩
  · exact (presentation.functor.map_comp j d).symm.trans (congrArg presentation.functor.map k)
  · have z := (presentation.functor.map_comp v n).symm.trans (congrArg presentation.functor.map l)
    unfold v at z
    rw [presentation.functor.map_preimage] at z
    exact z

section
variable {T V A W : Ordinary.{u+1}} {π : A ⟶ W} {α : T ⟶ A} {t : T ⟶ V}
    {s : V ⟶ W} {c : V ⟶ baseCodes} {β : T ⟶ codeSpace}
    {F : Composition π}

/-- Extend a classification square across a mono. The boundary identifies the
actual total map and the chosen operation as well as the code. -/
theorem classify [Mono s] (hπ : SmallFibers.{u+1, u} π) (hF : F.Lawful)
    (a : IsPullback α t π s) (b : IsPullback β t decoderMap c)
    (h : Composition.pull hF a = Composition.pull composition_lawful b) :
    ∃ (d : W ⟶ baseCodes) (n : A ⟶ codeSpace)
      (g : IsPullback n π decoderMap d),
      s ≫ d = c ∧ α ≫ n = β ∧ Composition.pull composition_lawful g = F := by
  let j := flat.map s
  let l := (presentation.counitIso.app V).hom
  let w := (presentation.counitIso.app W).hom
  let k := presentation.functor.preimage (l ≫ c)
  let C := along allFilled k
  let D := present π hπ hF
  let i := presentation.functor.map (lift (decoding underlying) k)
  let q := transfer_square (A := allFilled.family) k (Iso.refl _)
  have u : IsPullback i (bigDisplay C.family) decoderMap (l ≫ c) := by
    have e : IsPullback i (bigDisplay C.family) decoderMap (presentation.functor.map k) := q
    rw [show presentation.functor.map k = l ≫ c from presentation.functor.map_preimage _] at e
    exact e
  let v := b.lift i (bigDisplay C.family ≫ l) (u.w.trans (Category.assoc _ _ _).symm)
  have y : IsPullback v (bigDisplay C.family) t l := u.of_right' b
  have p : Composition.pull (Composition.pull_lawful composition_lawful b) y = C.comp := by
    refine (Composition.pull_paste composition_lawful b y).trans ?_
    exact comp_pull_eq _ q composition_lawful (b.lift_fst _ _ _)
      (presentation.functor.map_preimage _).symm
  let r := shrink_square π hπ
  let m := (v ≫ α) ≫ (shrinkTotal π hπ).inv
  have z : l ≫ s = presentation.functor.map j ≫ w := (presentation.counit_naturality s).symm
  have o : IsPullback m (bigDisplay C.family) (bigDisplay D.family) (presentation.functor.map j) := by
    have o := (y.paste_horiz a).paste_horiz (unshrink_square π hπ)
    rw [z, Category.assoc _ w, show w ≫ (presentation.counitIso.app W).inv = 𝟙 _ from
      Iso.hom_inv_id _, Category.comp_id] at o
    exact o
  have ho : Composition.pull D.lawful o = C.comp := by
    refine (Composition.pull_paste hF r o).trans ?_
    refine (comp_pull_eq _ (y.paste_horiz a) hF ?_ z.symm).trans ?_
    · exact ((Category.assoc (v ≫ α) _ _).trans ((congrArg ((v ≫ α) ≫ ·)
        (shrinkTotal π hπ).inv_hom_id).trans (Category.comp_id _)))
    · exact (Composition.pull_paste hF a y).symm.trans
        ((pull_congr y _ (Composition.pull_lawful composition_lawful b) h).trans p)
  have : Mono j := by unfold j; infer_instance
  obtain ⟨d, n, g, hc, hn, hr⟩ := extend D j k m o ho
  let b' := (unshrink_square π hπ).paste_horiz g
  refine ⟨_, _, b', ?_, ?_, ?_⟩
  · apply (cancel_epi l).1
    rw [← Category.assoc, z, Category.assoc]
    have a' : w ≫ (presentation.counitIso.app W).inv = 𝟙 _ := Iso.hom_inv_id _
    rw [← Category.assoc w, a', Category.id_comp]
    exact hc.trans (presentation.functor.map_preimage _)
  · have : IsIso v := y.isIso_fst_of_isIso
    apply (cancel_epi v).1
    exact (Category.assoc v α _).symm.trans ((Category.assoc (v ≫ α) _ _).symm.trans
      (hn.trans (b.lift_fst _ _ _).symm))
  · refine (Composition.pull_paste composition_lawful g (unshrink_square π hπ)).symm.trans ?_
    refine (pull_congr (unshrink_square π hπ) _ D.lawful hr).trans ?_
    refine (Composition.pull_paste hF r (unshrink_square π hπ)).trans ?_
    let i : IsPullback (𝟙 A) π π (𝟙 W) := IsPullback.of_horiz_isIso ⟨by simp⟩
    exact (comp_pull_eq _ i hF (Iso.inv_hom_id _) (Iso.inv_hom_id _)).trans (Composition.pull_id hF i)
end
end SquareKit.Cubical.SmoothModes.Mixed.Realign
