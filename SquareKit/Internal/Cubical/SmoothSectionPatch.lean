import SquareKit.Internal.Cubical.SmoothSectionApplication
import SquareKit.Internal.Cubical.SmoothSectionLine
import SquareKit.Internal.Cubical.SmoothVerticalNative

/-! Patch a section by evaluating every descent entry at the argument
restricted along its entire chain. No operation on the domain is needed. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A B M P W : Ordinary.{u}}
variable {f : A ⟶ W} {i : A ⟶ B} {q : M ⟶ B}

def applyInput (x : PatchInput (display f i q) X I) (a : Value A X I)
    (h : x.base = atLabel f a) : PatchInput q X I where
  sieve := x.sieve
  covers := x.covers
  base := atLabel i a
  data := {
    get {_} k {_ _} g hg c hc := app (x.data.get k g hg c hc) (move a (g ≫ c.path) k)
      ((x.over k g hg c hc).trans ((congrArg (fun w => move w (g ≫ c.path) k) h).trans
        (label_move _ _ _ _).symm))
    natural {J K} k l {_ Z} g hg c hc := by
      rw [← Vertical.move_cube]
      apply app_move
      · rw [Vertical.move_cube]
        exact x.data.natural _ _ _ _ _ _
      · rw [move_move, Category.comp_id, Chain.path_subst]
    omit_zero {J} k {_ Z _ V} g hg {c d} hc hd {u v} e := by
      symm
      have lift (N : Ordinary.{_}) (m : Value N V J) :
          (N.map v).app J m = move m v (𝟙 J) := by
        unfold move
        rw [(N.obj Z).map_id]
        rfl
      rw [lift]
      apply app_move
      · rw [← lift]
        exact (x.data.omit_zero _ _ _ _ _ e).symm
      · rw [move_move, Category.comp_id, e.path_eq, Category.assoc, Category.assoc] }
  over := by
    intro J k Y Z g hg c hc
    exact (app_over _ _ _).trans (label_move i a _ _)

theorem applyInput_act (x : PatchInput (display f i q) X I) (a : Value A X I)
    (h) (g : X ⟶ Y) (k : I ⟶ J) (d) :
    (applyInput x a h).act g k = applyInput (x.act g k) (move a g k) d := by
  refine PatchInput.ext rfl (label_move _ _ _ _).symm ?_
  intro K l U V u hu hv c hc
  apply app_congr rfl
  rw [move_move, Category.assoc]

theorem applyInput_unit (x : Covered (space f i q).left X I) (a : Value A X I)
    (h : atLabel (display f i q) x.val = atLabel f a) :
    applyInput (Covered.unit _ x) a h = Covered.unit q ⟨_,x.covers,app _ _ h⟩ := by
  refine PatchInput.ext rfl (app_over _ _ h).symm ?_
  intro J k Y Z g hg hg' c hc
  exact (app_move _ _ _ (g ≫ c.path) k _ rfl rfl).symm

theorem applyInput_congr {x y : PatchInput (display f i q) X I} {a b : Value A X I} {h d}
    (hx : x = y) (ha : a = b) : applyInput x a h = applyInput y b d := by
  subst y b
  rfl

abbrev inputs (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) :=
  Over.mk (PatchInput.projection (display f i q))
abbrev units (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) :=
  Over.mk (Covered.forget (space f i q).left ≫ display f i q)

theorem pair_eq {S : Over W} (x : Value (pullback S.hom f) X I) :
    atLabel S.hom (atLabel (pullback.fst S.hom f) x) = atLabel f (atLabel (pullback.snd S.hom f) x) :=
  congrArg (fun t => atLabel t x) pullback.condition

def inputMap (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) :
    pullback (inputs f i q).hom f ⟶ PatchInput.all q :=
  transformation (P := pullback (inputs f i q).hom f) (W := PatchInput.all q)
    (fun x => applyInput (atLabel (pullback.fst _ _) x) (atLabel (pullback.snd _ _) x)
      (pair_eq (S := inputs f i q) x)) (by
      intro X Y I J x g k
      let y : PatchInput (display f i q) X I := atLabel (pullback.fst _ _) x
      let a := atLabel (pullback.snd (inputs f i q).hom f) x
      have d : (y.act g k).base = atLabel f (move a g k) :=
        (congrArg (fun v => move v g k) (pair_eq (S := inputs f i q) x)).trans (label_move _ _ _ _).symm
      refine (PatchInput.move_eq _ _ _).trans ((applyInput_act y a _ g k d).trans (applyInput_congr ?_ ?_))
      · exact (PatchInput.move_eq y g k).symm.trans (label_move _ _ _ _).symm
      · exact (label_move _ _ _ _).symm)

def coveredMap (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) :
    pullback (units f i q).hom f ⟶ Covered.all M :=
  transformation (P := pullback (units f i q).hom f) (W := Covered.all M)
    (fun x =>
      let y : Covered (space f i q).left _ _ := atLabel (pullback.fst _ _) x
      ⟨_,y.covers,app y.val (atLabel (pullback.snd _ _) x) (pair_eq (S := units f i q) x)⟩) (by
      intro X Y I J x g k
      let y : Covered (space f i q).left X I := atLabel (pullback.fst _ _) x
      have d : y.act g k = atLabel (pullback.fst (units f i q).hom f) (move x g k) :=
        (Covered.move_eq y g k).symm.trans (label_move _ _ _ _).symm
      rw [Covered.move_eq]
      have hs := congrArg Covered.sieve d
      have hv := congrArg Covered.val d
      exact Covered.ext hs
        (app_move _ _ _ _ _ _ hv (label_move _ _ _ _).symm))

variable (R : Patching (Projection.ofMap q))

def patch (f : A ⟶ W) (i : A ⟶ B) : inputs f i q ⟶ space f i q :=
  (read _ _ _ _).symm ⟨inputMap f i q ≫ PatchInput.apply R, by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    let y : PatchInput q X I := atLabel (inputMap f i q) x
    exact R.patch_over y.covers y.base y.data y.over⟩

def inverse (f : A ⟶ W) (i : A ⟶ B) : cylinderOver (units f i q) ⟶ space f i q :=
  (readTrace _ _ _ _).symm ⟨((Covered.inverseLine (𝟙 M) R).reindex (coveredMap f i q)).traceMap, by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro z
    let y : Covered M X I := atLabel (coveredMap f i q) z.x
    exact (R.inverse_over _ y.covers y.val z.r).trans (app_over _ _ _)⟩

def unit (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) : units f i q ⟶ inputs f i q :=
  Over.homMk (Covered.unitMap _) rfl

def original (f : A ⟶ W) (i : A ⟶ B) (q : M ⟶ B) : units f i q ⟶ space f i q :=
  Over.homMk (Covered.forget _) rfl

theorem patch_app (x : PatchInput (display f i q) X I) (a : Value A X I)
    (h : x.base = atLabel f a) (e) :
    app (atLabel (patch R f i).left x) a e = atLabel (PatchInput.apply R) (applyInput x a h) := by
  let z := Patching.pair (IsPullback.of_hasPullback (inputs f i q).hom f) x a h
  refine (read_app_pair (patch R f i) x a h e).symm.trans ?_
  rw [patch, Equiv.apply_symm_apply]
  exact congrArg (atLabel (PatchInput.apply R))
    (applyInput_congr (h := pair_eq (S := inputs f i q) z) (Patching.pair_left _ _ _ _)
      (Patching.pair_right _ _ _ _))

theorem inverse_one (f : A ⟶ W) (i : A ⟶ B) :
    endpoint _ true ≫ inverse R f i = original f i q := by
  apply (read _ _ _ _).injective
  apply Subtype.ext
  rw [read_endpoint, inverse, Equiv.apply_symm_apply]
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let y : Covered M X I := atLabel (coveredMap f i q) x
  exact (R.one _ y.covers y.val).trans (read_app (original f i q) x (pair_eq (S := units f i q) x)).symm

theorem inverse_zero (f : A ⟶ W) (i : A ⟶ B) :
    endpoint _ false ≫ inverse R f i = unit f i q ≫ patch R f i := by
  apply (read _ _ _ _).injective
  apply Subtype.ext
  rw [read_endpoint, inverse, Equiv.apply_symm_apply, read_pre, patch, Equiv.apply_symm_apply]
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  let y : Covered M X I := atLabel (coveredMap f i q) x
  let m := ((Over.pullback f).map (unit f i q)).left
  let z := atLabel m x
  have l : atLabel (pullback.fst _ _) z =
      Covered.unit (display f i q) (atLabel (pullback.fst (units f i q).hom f) x) :=
    congrArg (fun d => atLabel d x)
      (show m ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (unit f i q).left from pullback.lift_fst _ _ _)
  have r : atLabel (pullback.snd _ _) z = atLabel (pullback.snd _ _) x :=
    congrArg (fun d => atLabel d x) (Over.w ((Over.pullback f).map (unit f i q)))
  have d : atLabel (inputMap f i q) z = Covered.unit q y :=
    (applyInput_congr (h := pair_eq (S := inputs f i q) z) l r).trans (applyInput_unit _ _ (pair_eq (S := units f i q) x))
  exact (R.zero _ y.covers y.val).trans (congrArg (atLabel (PatchInput.apply R)) d.symm)

def patching (f : A ⟶ W) (i : A ⟶ B) : Patching (Projection.ofMap (display f i q)) :=
  Patching.ofMaps (patch R f i).left (Line.fromTrace (inverse R f i).left)
    (Over.w (patch R f i)) (by
      intro X I x r
      exact congrArg (fun t : (cylinderOver (units f i q)).left ⟶ W =>
        atLabel t (X := X) (I := I) ⟨x,rfl,r⟩) (Over.w (inverse R f i)))
    (congrArg Over.Hom.left (inverse_zero R f i))
    (congrArg Over.Hom.left (inverse_one R f i))

end SquareKit.Cubical.SmoothModes.SectionSpace
