import SquareKit.Internal.Cubical.SmoothSectionApplication
import SquareKit.Internal.Cubical.SmoothPullbackComposition
import SquareKit.Internal.Cubical.SmoothPathLift

/-! To compose a dependent function, draw its far argument back along
the base line, then compose the evaluated box in the codomain. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A B M P Q W : Ordinary.{u}}
variable {f : A ⟶ W} {i : A ⟶ B} {q : M ⟶ B}
    {F : Composition f} {G : Composition q}
    {L : Line P W} {φ : Extent P}

def argument (F : Composition f) (L : Line P W) :
    Line (pullback (L.atEnd true) f) A :=
  F.returnLine (L.reindex (pullback.fst _ _)) (pullback.snd _ _) pullback.condition.symm

theorem argument_over (hF : F.Lawful) (L : Line P W) :
    (argument F L).Above f (L.reindex (pullback.fst _ _)) :=
  F.returnLine_over hF _

theorem argument_end (hF : F.Lawful) (L : Line P W) :
    (argument F L).atEnd true = pullback.snd _ _ :=
  F.returnLine_start hF _

variable (hF : F.Lawful) (b : Box (display f i q) L φ)

def applyBox (hF : F.Lawful) :
    Box q ((argument F L).post i) (φ.reindex (pullback.fst _ _)) where
  cap := transformation (P := pullback (L.atEnd true) f) (W := M)
    (fun x => app (atLabel b.cap (atLabel (pullback.fst _ _) x))
      ((argument F L).val x (Cube.endpoint _ false))
      ((congrArg (fun d => atLabel d (atLabel (pullback.fst _ _) x)) b.start).trans
        (argument_over hF L x _).symm)) (by
      intro X Y I J x g k
      apply app_move
      · rw [← label_move, ← label_move]
      · rw [Line.natural, Cube.comp_endpoint])
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact app_over _ _ _
  tube x h r := app (b.tube (atLabel (pullback.fst _ _) x) h r) ((argument F L).val x r)
    ((b.over _ h r).trans (argument_over hF L x r).symm)
  over _ _ _ := app_over _ _ _
  bottom x h := app_congr (b.bottom _ h) rfl
  natural x h r g k d := by
    apply app_move
    · change Face.Full (φ.val (atLabel (pullback.fst _ _) (move x g k))) at d
      revert d
      rw [label_move]
      exact fun h' => b.natural _ h _ _ _ h'
    · exact (argument F L).natural _ _ _ _

def result (hF : F.Lawful) (hG : G.Lawful) : Over.mk (L.atEnd true) ⟶ space f i q :=
  (read _ _ _ _).symm ⟨G.comp _ _ (applyBox b hF), (hG.over _ _ (applyBox b hF)).trans
    (congrArg (· ≫ i) (argument_end hF L))⟩

theorem read_result (hG : G.Lawful) :
    (read _ _ _ _ (result b hF hG)).val = G.comp _ _ (applyBox b hF) :=
  congrArg Subtype.val ((read _ _ _ _).apply_symm_apply _)

def change (f : A ⟶ W) (L : Line P W) (σ : Q ⟶ P) :
    pullback ((L.reindex σ).atEnd true) f ⟶ pullback (L.atEnd true) f :=
  pullback.lift (pullback.fst _ _ ≫ σ) (pullback.snd _ _) (by
    rw [Category.assoc]
    exact pullback.condition)

theorem returnLine_congr (F : Composition f) {K : Line P W} {a c : P ⟶ A} {u v}
    (e : L = K) (d : a = c) : F.returnLine L a u = F.returnLine K c v := by
  subst K c
  rfl

theorem argument_change (hF : F.Lawful) (L : Line P W) (σ : Q ⟶ P) :
    (argument F L).reindex (change f L σ) = argument F (L.reindex σ) := by
  let τ := change f L σ
  unfold argument Composition.returnLine
  rw [Composition.backwards_uniform _ _ hF τ]
  have e : (L.reindex (pullback.fst _ _)).reindex τ =
      (L.reindex σ).reindex (pullback.fst _ f) := by
    exact congrArg L.reindex (pullback.lift_fst _ _ _)
  have d : τ ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have m := returnLine_congr F (u := by rw [d,e]; exact pullback.condition.symm)
    (v := pullback.condition.symm) e d
  exact m

theorem result_change (hG : G.Lawful) (σ : Q ⟶ P) :
    (Over.homMk σ rfl : Over.mk ((L.reindex σ).atEnd true) ⟶ Over.mk (L.atEnd true)) ≫
      result b hF hG = result (b.reindex σ) hF hG := by
  apply (read _ _ _ _).injective
  apply Subtype.ext
  rw [read_along _ _ (change f L σ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    read_result, read_result, hG.uniform]
  apply Composition.comp_congr
  · exact congrArg (·.post i) (argument_change hF L σ)
  · exact congrArg φ.reindex (pullback.lift_fst _ _ _)
  · apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    apply app_congr
    · exact congrArg (atLabel b.cap) (congrArg (fun d => atLabel d x)
        (show change f L σ ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _))
    · exact congrArg (fun D => Line.val D x (Cube.endpoint _ false)) (argument_change hF L σ)
  · intro X I x hx hy r
    apply app_congr
    · have e := congrArg (fun d => atLabel d x)
        (show change f L σ ≫ pullback.fst _ _ = _ from pullback.lift_fst _ _ _)
      have eq {z w : Value P X I} (u : z = w) (hz hw) :
          b.tube z hz r = b.tube w hw r := by subst w; rfl
      exact eq e hx hy
    · exact congrArg (fun D => Line.val D x r) (argument_change hF L σ)

theorem result_at (hG : G.Lawful) (x : Value P X I) (a : Value A X I)
    (h : atLabel (L.atEnd true) x = atLabel f a) (e) :
    app (atLabel (result b hF hG).left x) a e =
      atLabel (G.comp _ _ (applyBox b hF))
        (Patching.pair (IsPullback.of_hasPullback (L.atEnd true) f) x a h) := by
  exact (read_app_pair (result b hF hG) x a h e).symm.trans
    (congrArg (fun d => atLabel d _) (read_result hF b hG))

theorem result_full_at (hG : G.Lawful) (x : Value P X I) (hx : Face.Full (φ.val x))
    (a : Value A X I) (e d) :
    app (atLabel (result b hF hG).left x) a e = app (b.tube x hx (Cube.endpoint _ true)) a d := by
  have v : atLabel (L.atEnd true) x = atLabel f a := (b.over x hx _).symm.trans d
  let z := Patching.pair (IsPullback.of_hasPullback (L.atEnd true) f) x a v
  have l : atLabel (pullback.fst _ _) z = x := Patching.pair_left _ _ _ _
  have m : Face.Full ((φ.reindex (pullback.fst (L.atEnd true) f)).val z) := by
    change Face.Full (φ.val (atLabel _ z))
    rw [l]
    exact hx
  refine (result_at hF b hG x a v e).trans ((hG.full _ _ (applyBox b hF) z m).trans ?_)
  apply app_congr
  · have eq {x y : Value P X I} (u : x = y) (h k) :
        b.tube x h (Cube.endpoint _ true) = b.tube y k (Cube.endpoint _ true) := by subst y; rfl
    exact eq l m hx
  · exact (congrArg (fun t => atLabel t z) (argument_end hF L)).trans (Patching.pair_right _ _ _ _)

theorem result_full (hG : G.Lawful) (x : Value P X I) (hx : Face.Full (φ.val x)) :
    atLabel (result b hF hG).left x = b.tube x hx (Cube.endpoint _ true) := by
  refine app_ext _ _ ((congrArg (fun t => atLabel t x) (Over.w (result b hF hG))).trans
    (b.over x hx _).symm) ?_
  intro Y J g k a e d
  have hy : Face.Full (φ.val (move x g k)) := by
    rw [← φ.natural]
    exact Face.full_substitute _ _ hx
  have l := (label_move (result b hF hG).left x g k).symm
  have n := b.natural x hx (Cube.endpoint _ true) g k hy
  rw [Cube.comp_endpoint] at n
  exact (app_congr l (rfl : a = a) (d := by rw [← l]; exact e)).trans
    ((result_full_at hF b hG _ hy a _ (by rw [← n]; exact d)).trans (app_congr n.symm rfl))

def compose (i : A ⟶ B) (hF : F.Lawful) (hG : G.Lawful) : Composition (display f i q) where
  comp _ _ b := (result b hF hG).left

theorem compose_lawful (i : A ⟶ B) (hF : F.Lawful) (hG : G.Lawful) :
    (compose i hF hG).Lawful where
  over _ _ b := Over.w (result b hF hG)
  full _ _ b := fun x h => result_full hF b hG x h
  uniform _ _ b σ := congrArg Over.Hom.left (result_change hF b hG σ)

end SquareKit.Cubical.SmoothModes.SectionSpace
