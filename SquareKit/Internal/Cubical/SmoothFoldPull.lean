import SquareKit.Internal.Cubical.SmoothTreeFold
import SquareKit.Internal.Cubical.SmoothTreeChange
import SquareKit.Internal.Cubical.SmoothLocalOperations

/-! Relabeling commutes strictly with folding into pulled local operations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.IndexedTree
open CategoryTheory Opposite Limits SmoothPresentationSite StageBox
universe u
variable {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {A B W V : Ordinary.{u}}
    {α : A ⟶ B} {p : A ⟶ W} {q : B ⟶ V} {σ : W ⟶ V}
    (Q : LocalOperations q) (e : IsPullback α p q σ)

theorem TubeOver.post {φ : Face.Carrier I.unop.dimension} {m : Value A X I}
    {t : TubeBranches (Value A) X (I := I) φ} (ht : TubeOver (Projection.ofMap p) m t)
    (h : α ≫ q = p ≫ σ) :
    TubeOver (φ := φ) (Projection.ofMap q) (atLabel α m)
      (fun {_} k hk {_} f r => atLabel α (t k hk f r)) where
  over {_} k hk {_} f r := (Patching.square h _).trans ((congrArg (atLabel σ) (ht.over k hk f r)).trans
    ((label_move σ _ f k).trans (congrArg (fun x => move x f k) (Patching.square h m).symm)))
  bottom {_} k hk {_} f := (congrArg (atLabel α) (ht.bottom k hk f)).trans (label_move _ _ _ _)
  natural f k hk r g l hl := (label_move α _ g l).symm.trans
    (congrArg (atLabel α) (ht.natural f k hk r g l hl))

theorem TubeOver.finish_pull {φ : Face.Carrier I.unop.dimension} {m : Value A X I}
    {t : TubeBranches (Value A) X (I := I) φ} (ht : TubeOver (Projection.ofMap p) m t) :
    atLabel α (ht.finish (Q.pull e).comp.homogeneous) =
      (ht.post e.w).finish Q.comp.homogeneous := by
  refine (congrArg (fun g => atLabel g (origin X I)) (Composition.pull_label Q.lawful e ht.box)).trans ?_
  apply congrArg (fun g => atLabel g (origin X I))
  refine HomogeneousOp.run_congr Q.comp.homogeneous
    (p := observe (atLabel p m) ≫ σ) (ht.box.post e.w) (c := (ht.post e.w).box) ?_ rfl ?_ ?_
  · apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext J
    apply ConcreteCategory.hom_ext
    intro x
    exact (label_move σ (atLabel p m) x.1 x.2.down.op).trans
      (congrArg (fun z => move z x.1 x.2.down.op) (Patching.square e.w m).symm)
  · apply NatTrans.ext
    funext Y
    apply NatTrans.ext
    funext J
    apply ConcreteCategory.hom_ext
    intro x
    exact label_move α m x.1 x.2.down.op
  · intros
    rfl

variable {C D : Ordinary.{u}} {π : C ⟶ W} {τ : D ⟶ V} {β : C ⟶ D}
    {a : C ⟶ A} {b : D ⟶ B} (ha : a ≫ p = π) (hb : b ≫ q = τ)
    (h : β ≫ τ = π ≫ σ) (l : a ≫ α = β ≫ b)

abbrev localAlgebra (P : LocalOperations p) (ha : a ≫ p = π) :=
  algebraOfPatch P.patch a ha (Composition.homogeneous_lawful P.lawful)

include h l in
theorem Eval.pull {w : Value W X I} {t : Raw C X I} {m : Value A X I}
    (s : Eval (localAlgebra (Q.pull e) ha) w t m) :
    Eval (localAlgebra Q hb) (atLabel σ w) (t.map β) (atLabel α m) := by
  induction s with
  | leaf x hx =>
    rw [show atLabel α ((localAlgebra (Q.pull e) ha).leaf x) = atLabel b (atLabel β x) from
      congrArg (fun g => atLabel g x) l]
    exact .leaf _ ((Patching.square h x).trans (congrArg (atLabel σ) hx))
  | @patch X I w S hs t d hd _ ih =>
    erw [Q.patch.pull_patch e hs w d hd]
    apply Eval.patch (d := Descent.map α d) (hd := Patching.over_map e.w hd)
      (p := fun {_} k {_ _} f hf c hc => (t k f hf c hc).map β)
    intro J k Y Z f hf c hc
    rw [← label_move]
    exact ih k f hf c hc
  | @linv X I w S hs t r h0 h1 m _ ih =>
    erw [Q.patch.pull_inverse e S hs m r]
    exact .linv ih
  | @hcomp X I w φ hf t u m s _ hs _ ih is =>
    erw [TubeOver.finish_pull Q e hs]
    apply Eval.hcomp (t := fun {_} k hk {_} f r => (u k hk f r).map β) _ ih (hs.post e.w)
    intro J k hk Y f r
    rw [← label_move]
    exact is k hk f r

include l in
theorem fold_pull :
    (localAlgebra (Q.pull e) ha).foldMap ≫ α = mapTrees h ≫ (localAlgebra Q hb).foldMap := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro t
  exact (Eval.pull Q e ha hb h l ((localAlgebra (Q.pull e) ha).eval_fold t)).unique
    ((localAlgebra Q hb).eval_fold (atLabel (mapTrees h) t))

end SquareKit.Cubical.SmoothModes.IndexedTree
