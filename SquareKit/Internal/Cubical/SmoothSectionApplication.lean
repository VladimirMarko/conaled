import SquareKit.Internal.Cubical.SmoothTreeSize
import SquareKit.Internal.Cubical.SmoothSectionSpace
import SquareKit.Internal.Cubical.SmoothPullbackPatch
import SquareKit.Internal.Cubical.SmoothTubeComposition

/-! Evaluate a section at a generalized argument. The resulting observations
separate sections and control the size of every fiber independently of the base. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A B M P W : Ordinary.{u}}
variable {f : A ⟶ W} {i : A ⟶ B} {q : M ⟶ B}

abbrev display (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) := (space f i q).hom

def evaluation (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) : pullback (display f i q) f ⟶ M :=
  (read f i q _ (𝟙 _)).val

theorem evaluation_over (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) :
    evaluation f i q ≫ q = pullback.snd _ _ ≫ i := (read f i q _ (𝟙 _)).property

def app (s : Value (space f i q).left X I) (a : Value A X I)
    (e : atLabel (display f i q) s = atLabel f a) : Value M X I :=
  atLabel (evaluation f i q) (Patching.pair (IsPullback.of_hasPullback _ _) s a e)

theorem app_over (s : Value (space f i q).left X I) (a : Value A X I) (e) :
    atLabel q (app s a e) = atLabel i a := by
  let sq := IsPullback.of_hasPullback (display f i q) f
  exact (congrArg (fun d => atLabel d (Patching.pair sq s a e)) (evaluation_over f i q)).trans
    (congrArg (atLabel i) (Patching.pair_right _ _ _ _))

theorem app_move (s : Value (space f i q).left X I) (a : Value A X I) (e)
    (g : X ⟶ Y) (k : I ⟶ J) {t : Value (space f i q).left Y J} {b : Value A Y J} (d)
    (hs : move s g k = t) (ha : move a g k = b) :
    move (app s a e) g k = app t b d :=
  (label_move _ _ _ _).symm.trans (congrArg (atLabel (evaluation f i q))
    (Patching.pair_move _ _ _ _ _ _ _ hs ha))

theorem app_congr {s t : Value (space f i q).left X I} {a b : Value A X I} {e d}
    (hs : s = t) (ha : a = b) : app s a e = app t b d := by
  subst t b
  rfl

variable {S : Over W}
theorem read_app (s : S ⟶ space f i q) (p : Value (pullback S.hom f) X I) (e) :
    atLabel (read f i q S s).val p =
      app (atLabel s.left (atLabel (pullback.fst _ _) p)) (atLabel (pullback.snd _ _) p) e := by
  have h := read_pre (𝟙 (space f i q)) s
  rw [Category.comp_id] at h
  rw [h]
  apply congrArg (atLabel (evaluation f i q))
  let sq := IsPullback.of_hasPullback (display f i q) f
  apply Types.ext_of_isPullback ((sq.app X).app I)
  · exact (congrArg (fun d => atLabel d p) (show ((Over.pullback f).map s).left ≫
        pullback.fst _ _ = pullback.fst _ _ ≫ s.left from pullback.lift_fst _ _ _)).trans
      (Patching.pair_left _ _ _ _).symm
  · exact (congrArg (fun d => atLabel d p) (Over.w ((Over.pullback f).map s))).trans
      (Patching.pair_right _ _ _ _).symm

theorem read_app_pair (s : S ⟶ space f i q) (x : Value S.left X I) (a : Value A X I)
    (h : atLabel S.hom x = atLabel f a) (e) :
    atLabel (read f i q S s).val (Patching.pair (IsPullback.of_hasPullback _ _) x a h) =
      app (atLabel s.left x) a e := by
  let sq := IsPullback.of_hasPullback S.hom f
  let z := Patching.pair sq x a h
  have l : atLabel (pullback.fst _ _) z = x := Patching.pair_left _ _ _ _
  have r : atLabel (pullback.snd _ _) z = a := Patching.pair_right _ _ _ _
  exact (read_app s z (by rw [l,r]; exact e)).trans (app_congr (congrArg (atLabel s.left) l) r)

theorem app_ext (s t : Value (space f i q).left X I)
    (b : atLabel (display f i q) s = atLabel (display f i q) t)
    (h : ∀ {Y : Siteᵒᵖ} {J : Cubeᵒᵖ} (g : X ⟶ Y) (k : I ⟶ J) (a : Value A Y J) (e d),
      app (move s g k) a e = app (move t g k) a d) : s = t := by
  let S := Over.mk (StageBox.observe s ≫ display f i q)
  let u : S ⟶ space f i q := Over.homMk (StageBox.observe s) rfl
  have w : StageBox.observe t ≫ display f i q = S.hom := by
    apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext J
    apply ConcreteCategory.hom_ext
    intro z
    exact (label_move _ t z.1 z.2.down.op).trans
      ((congrArg (fun v => move v z.1 z.2.down.op) b.symm).trans (label_move _ s z.1 z.2.down.op).symm)
  let v : S ⟶ space f i q := Over.homMk (StageBox.observe t) w
  suffices e : u = v from
    (StageBox.observe_origin s).symm.trans ((congrArg (fun m : S ⟶ space f i q =>
      atLabel m.left (StageBox.origin X I)) e).trans (StageBox.observe_origin t))
  apply (read _ _ _ _).injective
  apply Subtype.ext
  apply NatTrans.ext
  funext Y
  apply NatTrans.ext
  funext J
  apply ConcreteCategory.hom_ext
  intro z
  let x := atLabel (pullback.fst S.hom f) z
  let a := atLabel (pullback.snd S.hom f) z
  have d (m : S ⟶ space f i q) : atLabel (display f i q) (atLabel m.left x) = atLabel f a :=
    congrArg (fun k => atLabel k z) ((Category.assoc _ _ _).trans
      ((congrArg (pullback.fst S.hom f ≫ ·) (Over.w m)).trans pullback.condition))
  exact (read_app u z (d u)).trans ((h x.1 x.2.down.op a (d u) (d v)).trans (read_app v z (d v)).symm)

universe v
theorem small_fibers (i : A ⟶ B) (hf : SmallFibers.{u,v} f)
    (hq : SmallFibers.{u,v} q) : SmallFibers.{u,v} (display f i q) := by
  intro X I w
  let D (Y : Siteᵒᵖ) (J : Cubeᵒᵖ) (g : X ⟶ Y) (k : I ⟶ J) :=
    {a : Value A Y J // atLabel f a = move w g k}
  let R (Y : Siteᵒᵖ) (J : Cubeᵒᵖ) (a : Value A Y J) :=
    {m : Value M Y J // atLabel q m = atLabel i a}
  let Codes := ∀ (Y : Siteᵒᵖ) (J : Cubeᵒᵖ) (g : X ⟶ Y) (k : I ⟶ J)
    (a : D Y J g k), R Y J a.val
  have : Small.{v} Codes := by
    have : ∀ Y J g k, Small.{v} (D Y J g k) := fun _ _ g k => hf (move w g k)
    have : ∀ Y J a, Small.{v} (R Y J a) := fun _ _ a => hq (atLabel i a)
    unfold Codes
    infer_instance
  let encode : {s : Value (space f i q).left X I // atLabel (display f i q) s = w} → Codes :=
    fun s Y J g k a =>
      have e := (label_move (display f i q) s.val g k).trans
        ((congrArg (fun y => move y g k) s.property).trans a.property.symm)
      ⟨app _ _ e, app_over _ _ _⟩
  apply small_of_injective (f := encode)
  intro s t h
  apply Subtype.ext
  refine app_ext _ _ (s.property.trans t.property.symm) ?_
  intro Y J g k a e d
  have ha : atLabel f a = move w g k := e.symm.trans ((label_move _ _ _ _).trans
    (congrArg (fun y => move y g k) s.property))
  exact congrArg (fun u : Codes => (u Y J g k ⟨a,ha⟩).val) h
end SquareKit.Cubical.SmoothModes.SectionSpace
