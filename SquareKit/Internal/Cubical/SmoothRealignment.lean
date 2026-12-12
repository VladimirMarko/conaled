import SquareKit.Internal.FunctorRealignment
import SquareKit.Internal.Cubical.SmoothDecoderEquiv

/-! Realign a split filled family along a mono by copying its fibers and
pulling back its chosen composition. Recover the specified boundary map. -/

set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Realign
open CategoryTheory Limits Opposite SmoothPresentationSite RepresentableClassification
open SplitPresheaf PresheafFamily.Projection Charts IndexedTree Decoding
universe u
variable {Γ : Base.{u}} {Ξ Ω : Large.{u}} {A : FamilyOn Ξ} {B : FamilyOn Ω}
    {j : Ω ⟶ Ξ}

abbrev asDisplay (Ξ : Large.{u}) : (Ξ.Elements ⥤ Type u) ⥤ Over Ξ :=
  (Functor.whiskeringRight _ _ _).obj uliftFunctor.{u+1, u} ⋙
    (ElementFamilies.equivalence Ξ).inverse

theorem fibers (m : extension (B ⋙ uliftFunctor.{u+1, u}) ⟶ extension (A ⋙ uliftFunctor.{u+1, u}))
    (h : IsPullback m (p (B ⋙ uliftFunctor.{u+1, u})) (p (A ⋙ uliftFunctor.{u+1, u})) j) :
    ∃ e : B ≅ j.mapElements ⋙ A, (spaceIso (Functor.isoWhiskerRight e uliftFunctor.{u+1, u})).hom ≫
      lift (A ⋙ uliftFunctor.{u+1, u}) j = m := by
  let q := extension_pullback (A ⋙ uliftFunctor.{u+1, u}) j
  let r : (asDisplay Ω).obj B ≅ (asDisplay Ω).obj (j.mapElements ⋙ A) :=
    Over.isoMk (IsPullback.isoIsPullback _ _ h q) (IsPullback.isoIsPullback_hom_snd _ _ h q)
  let F := asDisplay Ω
  let e := F.preimageIso r
  refine ⟨e, ?_⟩
  have g : F.map e.hom = r.hom := F.map_preimage r.hom
  exact (congrArg (fun t => Over.Hom.left t ≫ lift (A ⋙ uliftFunctor.{u+1, u}) j) g).trans
    (IsPullback.isoIsPullback_hom_fst _ _ h q)

theorem injective (j : Ω ⟶ Ξ) [Mono j] : Function.Injective j.mapElements.obj := by
  intro x y h
  have k := congrArg (fun t => Functor.Elements.obj t) h
  apply Functor.Elements.ext x y k
  apply (mono_iff_injective (j.app y.obj)).mp (by infer_instance)
  rw [j.naturality_apply]
  exact (show ∀ (x y : Ξ.Elements) (e : x = y),
    Ξ.map (eqToHom (congrArg (fun t => Functor.Elements.obj t) e)) x.val = y.val by
      intro x y e
      subst y
      simp) _ _ h

variable (D : FilledOn Ξ) (j : Ω ⟶ Ξ)

abbrev transfer (e : B ≅ j.mapElements ⋙ A) :=
  (spaceIso (Functor.isoWhiskerRight e uliftFunctor.{u+1, u})).hom ≫
    lift (A ⋙ uliftFunctor.{u+1, u}) j

theorem transfer_square (e : B ≅ j.mapElements ⋙ A) :
    IsPullback (presentation.functor.map (transfer j e)) (bigDisplay B)
      (bigDisplay A) (presentation.functor.map j) := by
  have q := (space_square (Functor.isoWhiskerRight e uliftFunctor.{u+1, u})).paste_horiz
    (extension_pullback (A ⋙ uliftFunctor.{u+1, u}) j)
  rw [Category.id_comp] at q
  exact q.map _

def along (D : FilledOn Ξ) (j : Ω ⟶ Ξ) : FilledOn Ω :=
  ⟨_, Composition.pull D.lawful (transfer_square (A := D.family) j (Iso.refl _)),
    Composition.pull_lawful D.lawful (transfer_square (A := D.family) j (Iso.refl _))⟩

theorem along_view (s : raisedContext Γ ⟶ Ω) :
    (along D j).view s = D.view (s ≫ j) := by
  apply Filled.eq_of_comp
  refine congrArg Composition.lower ?_
  refine (Composition.pull_paste D.lawful (transfer_square (A := D.family) j (Iso.refl _))
    (compare_square (along D j).family s)).trans ?_
  exact comp_pull_eq _ _ D.lawful
    (presentation.functor.map_comp (compare (along D j).family s)
      (transfer (A := D.family) j (Iso.refl _))).symm
    (presentation.functor.map_comp s j).symm

theorem along_code : (along D j).code = j ≫ D.code := by
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  exact (along_view D j (chart (Ω.elementsMk I x))).trans
    (congrArg D.view (chart_post j (Ω.elementsMk I x)).symm)

variable {H : FamilyOn Ξ}
abbrev rename (r : H ≅ A) := (spaceIso (Functor.isoWhiskerRight r uliftFunctor.{u+1, u})).hom

theorem rename_square (r : H ≅ A) :
    IsPullback (presentation.functor.map (rename r)) (bigDisplay H) (bigDisplay A) (𝟙 _) := by
  have q := (space_square (Functor.isoWhiskerRight r uliftFunctor.{u+1, u})).map presentation.functor
  rw [presentation.functor.map_id] at q
  exact q

def renamed (r : H ≅ D.family) : FilledOn Ξ :=
  ⟨H, Composition.pull D.lawful (rename_square r),
    Composition.pull_lawful D.lawful (rename_square r)⟩

theorem filled_eq {F G : Composition (bigDisplay B)} {hF : F.Lawful} {hG : G.Lawful}
    (h : F = G) : FilledOn.mk B F hF = FilledOn.mk B G hG := by
  subst G
  rfl

theorem along_renamed (r : H ≅ D.family) (e : B ≅ j.mapElements ⋙ D.family)
    (p : j.mapElements ⋙ H = B)
    (h : Functor.whiskerLeft j.mapElements r.hom = eqToHom p ≫ e.hom) :
    along (renamed D r) j = ⟨B, Composition.pull D.lawful (transfer_square j e),
      Composition.pull_lawful D.lawful (transfer_square j e)⟩ := by
  subst B
  rw [eqToHom_refl, Category.id_comp] at h
  have k : e = Functor.isoWhiskerLeft j.mapElements r := Iso.ext h.symm
  subst e
  apply filled_eq
  refine (Composition.pull_paste D.lawful (rename_square r)
    (transfer_square (A := H) j (Iso.refl _))).trans ?_
  exact comp_pull_eq _ _ D.lawful
    (presentation.functor.map_comp (transfer (A := H) j (Iso.refl _)) (rename r)).symm
    (Category.comp_id _)

theorem relative [Mono j] (C : FilledOn Ω)
    (m : extension (C.family ⋙ uliftFunctor.{u+1, u}) ⟶ extension (D.family ⋙ uliftFunctor.{u+1, u}))
    (q : IsPullback m (p (C.family ⋙ uliftFunctor.{u+1, u})) (p (D.family ⋙ uliftFunctor.{u+1, u})) j)
    (h : Composition.pull D.lawful (q.map presentation.functor) = C.comp) :
    ∃ (H : FamilyOn Ξ) (r : H ≅ D.family) (a : j.mapElements ⋙ H = C.family),
      j ≫ (renamed D r).code = C.code ∧
      transfer (A := H) j (eqToIso a.symm) ≫ rename r = m := by
  obtain ⟨e, rfl⟩ := fibers m q
  obtain ⟨H, r, a, l⟩ := Realignment.realign j.mapElements D.family C.family (injective j) e
  refine ⟨H, r, a, ?_, ?_⟩
  · rw [← along_code, along_renamed D j r e a l]
    exact congrArg FilledOn.code (filled_eq h)
  · have aux : ∀ (B : FamilyOn Ω) (a : j.mapElements ⋙ H = B)
        (e : B ≅ j.mapElements ⋙ D.family),
        Functor.whiskerLeft j.mapElements r.hom = eqToHom a ≫ e.hom →
        transfer (A := H) j (eqToIso a.symm) ≫ rename r = transfer j e := by
      intro B a e l
      subst B
      rw [eqToHom_refl, Category.id_comp] at l
      have k : e = Functor.isoWhiskerLeft j.mapElements r := Iso.ext l.symm
      subst e
      rfl
    exact aux _ _ _ l

abbrev classifyFilled (C : FilledOn Ω) :=
  classifyOn C.family underlying C.code C.recovery

theorem transfer_code (C : FilledOn Ξ) (c : Ω ⟶ filledSystem.codes)
    (a : j.mapElements ⋙ C.family = c.mapElements ⋙ filledDecode) (k : j ≫ C.code = c) :
    transfer (A := C.family) j (eqToIso a.symm) ≫ classifyFilled C =
      lift (decoding underlying) c := by
  subst c
  have aux : ∀ (B : FamilyOn Ω) (p : B = j.mapElements ⋙ C.family)
      (I) (x : (extension (B ⋙ uliftFunctor.{u+1, u})).obj I),
      HEq ((transfer j (eqToIso p)).app I x).2.down x.2.down := by
    intro B p I x
    subst B
    rfl
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  apply Sigma.ext
  · rfl
  · let y := (transfer (A := C.family) j (eqToIso a.symm)).app I x
    exact up_heq ((inv_heq C.family (Ξ.elementsMk I y.1) y.2.down).trans
      (aux _ a.symm I x))

theorem pull_congr {A B W V : Ordinary.{u}} {α : A ⟶ B} {σ : W ⟶ V}
    {π : A ⟶ W} {τ : B ⟶ V} {F G : Composition τ}
    (q : IsPullback α π τ σ) (hF : F.Lawful) (hG : G.Lawful) (h : F = G) :
    Composition.pull hF q = Composition.pull hG q := by
  subst G
  rfl

theorem aligned [Mono j] (c : Ω ⟶ filledSystem.codes)
    (m : extension (tySub (decoding underlying) c) ⟶ extension (D.family ⋙ uliftFunctor.{u+1, u}))
    (q : IsPullback m (p (tySub (decoding underlying) c)) (p (D.family ⋙ uliftFunctor.{u+1, u})) j)
    (h : Composition.pull D.lawful (q.map presentation.functor) = (along allFilled c).comp) :
    ∃ (d : Ξ ⟶ filledSystem.codes)
      (n : extension (D.family ⋙ uliftFunctor.{u+1, u}) ⟶ extension (decoding underlying))
      (b : IsPullback (presentation.functor.map n) (bigDisplay D.family)
        decoderMap (presentation.functor.map d)),
      j ≫ d = c ∧ m ≫ n = lift (decoding underlying) c ∧
      Composition.pull composition_lawful b = D.comp := by
  obtain ⟨H, r, a, k, v⟩ := relative D j (along allFilled c) m q h
  rw [along_code, filled_id, Category.comp_id] at k
  let E := renamed D r
  let l := rename_square r.symm
  let t := on_square E.family underlying E.code E.recovery
  let n := rename r.symm ≫ classifyFilled E
  have b : IsPullback (presentation.functor.map n) (bigDisplay D.family) decoderMap
      (presentation.functor.map E.code) := by
    have u := l.paste_horiz t
    rw [Category.id_comp] at u
    unfold n
    erw [presentation.functor.map_comp]
    exact u
  refine ⟨E.code, n, b, k, ?_, ?_⟩
  · unfold n
    erw [← v, Category.assoc, ← Category.assoc (rename r)]
    have z : rename r ≫ rename r.symm = 𝟙 _ :=
      (spaceIso (Functor.isoWhiskerRight r uliftFunctor.{u+1, u})).hom_inv_id
    erw [z, Category.id_comp]
    exact transfer_code j E c a k
  · refine (comp_pull_eq b (l.paste_horiz t) composition_lawful (presentation.functor.map_comp _ _)
      (Category.id_comp _).symm).trans ?_
    refine (Composition.pull_paste composition_lawful t l).symm.trans ?_
    refine (pull_congr l _ E.lawful (recover_on E)).trans ?_
    refine (Composition.pull_paste D.lawful (rename_square r) l).trans ?_
    let i : IsPullback (𝟙 _) (bigDisplay D.family) (bigDisplay D.family) (𝟙 _) :=
      IsPullback.of_horiz_isIso ⟨by simp⟩
    exact (comp_pull_eq _ i D.lawful
      ((presentation.functor.mapIso (spaceIso (Functor.isoWhiskerRight r uliftFunctor.{u+1, u}))).inv_hom_id)
      (Category.id_comp _)).trans (Composition.pull_id D.lawful i)

end SquareKit.Cubical.SmoothModes.Mixed.Realign
