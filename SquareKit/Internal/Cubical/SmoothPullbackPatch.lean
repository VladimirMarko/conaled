import SquareKit.Internal.Cubical.SmoothTreeAlgebra
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! Pull patching back along an arbitrary pullback square. Both
components determine the result uniquely. -/
set_option warningAsError true
noncomputable section
set_option autoImplicit false
namespace SquareKit.Cubical.SmoothModes.IndexedTree.Patching
open CategoryTheory Limits Opposite SmoothPresentationSite
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {A B W V : Ordinary.{u}}
variable {α : A ⟶ B} {π : A ⟶ W} {τ : B ⟶ V} {σ : W ⟶ V}
    (R : Patching (Projection.ofMap τ)) (e : IsPullback α π τ σ)

def pair (b : Value B X I) (w : Value W X I) (h : atLabel τ b = atLabel σ w) :
    Value A X I := (Types.exists_of_isPullback ((e.app X).app I) b w h).choose

theorem pair_left (b : Value B X I) (w : Value W X I) (h) :
    atLabel α (pair e b w h) = b :=
  (Types.exists_of_isPullback ((e.app X).app I) b w h).choose_spec.1

theorem pair_right (b : Value B X I) (w : Value W X I) (h) :
    atLabel π (pair e b w h) = w :=
  (Types.exists_of_isPullback ((e.app X).app I) b w h).choose_spec.2

theorem pair_move (b : Value B X I) (w : Value W X I) (h) (f : X ⟶ Y) (k : I ⟶ J)
    {c : Value B Y J} {v : Value W Y J} (h') (hb : move b f k = c) (hw : move w f k = v) :
    move (pair e b w h) f k = pair e c v h' := by
  apply Types.ext_of_isPullback ((e.app Y).app J)
  · exact (label_move α _ _ _).trans ((congrArg (fun z => move z f k) (pair_left _ _ _ _)).trans
      (hb.trans (pair_left _ _ _ _).symm))
  · exact (label_move π _ _ _).trans ((congrArg (fun z => move z f k) (pair_right _ _ _ _)).trans
      (hw.trans (pair_right _ _ _ _).symm))

theorem over_map (eq : α ≫ τ = π ≫ σ) {S : Sieve X.unop} {w : Value W X I} {d : Descent A S I}
    (hd : PatchOver (Projection.ofMap π) w d) :
    PatchOver (Projection.ofMap τ) (atLabel σ w) (Descent.map α d) := by
  intro J k Y Z f hf c hc
  exact (congrArg (fun z => atLabel z (d.get k f hf c hc)) eq).trans
    ((congrArg (atLabel σ) (hd _ _ _ _ _)).trans (label_move _ _ _ _))

theorem square (eq : α ≫ τ = π ≫ σ) (a : Value A X I) :
    atLabel τ (atLabel α a) = atLabel σ (atLabel π a) :=
  congrArg (fun z => atLabel z a) eq

theorem patch_congr {S : Sieve X.unop} {hs} {w v : Value V X I} {d c : Descent B S I}
    {hd : PatchOver (Projection.ofMap τ) w d} {hc : PatchOver (Projection.ofMap τ) v c}
    (h : w = v) (j : d = c) : R.patch hs w d hd = R.patch hs v c hc := by
  subst v c
  rfl

def pull : Patching (Projection.ofMap π) where
  patch hs w d hd :=
    pair e _ w (R.patch_over hs _ _ (over_map e.w hd))
  patch_over _ _ _ _ := pair_right _ _ _ _
  patch_move hs w d hd f k := by
    refine pair_move _ _ _ _ _ _ _ ?_ rfl
    refine (R.patch_move _ _ _ (over_map e.w hd) f k).trans ?_
    exact patch_congr _ (label_move σ w f k).symm rfl
  inverse S hs m s := pair e _ (atLabel π m)
    ((R.inverse_over S hs (atLabel α m) s).trans (square e.w m))
  inverse_over _ _ _ _ := pair_right _ _ _ _
  zero {X I} S hs m := by
    apply Types.ext_of_isPullback ((e.app X).app I)
    · refine (pair_left _ _ _ _).trans (Eq.trans ?_ (pair_left _ _ _ _).symm)
      refine (R.zero _ _ _).trans ?_
      refine patch_congr _ (square e.w m) ?_
      apply Descent.ext
      funext J k Y Z f hf c hc
      exact (label_move α m _ _).symm
    · exact (pair_right _ _ _ _).trans (pair_right _ _ _ _).symm
  one {X I} S hs m := by
    apply Types.ext_of_isPullback ((e.app X).app I)
    · exact (pair_left _ _ _ _).trans (R.one _ _ _)
    · exact pair_right _ _ _ _
  inverse_move S hs m s f k := by
    refine pair_move _ _ _ _ _ _ _ ?_ (label_move π m f k).symm
    rw [R.inverse_move, label_move]

theorem pull_patch {S : Sieve X.unop} (hs : S ∈ SquareKit.SmoothOpenSite.topology X.unop)
    (w : Value W X I) (d : Descent A S I) (hd : PatchOver (Projection.ofMap π) w d) :
    atLabel α ((R.pull e).patch hs w d hd) = R.patch hs _ _ (over_map e.w hd) :=
  pair_left e _ _ (R.patch_over hs _ _ (over_map e.w hd))

theorem pull_inverse (S : Sieve X.unop) (hs : S ∈ SquareKit.SmoothOpenSite.topology X.unop)
    (a : Value A X I) (s : Chain.Weight I) :
    atLabel α ((R.pull e).inverse S hs a s) = R.inverse S hs (atLabel α a) s :=
  pair_left e _ _ ((R.inverse_over S hs (atLabel α a) s).trans (square e.w a))

theorem ext {D : Projection A W} {R T : Patching D}
    (p : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} {S : Sieve X.unop} (hs) (w : Value W X I) (d : Descent A S I)
      (hd), R.patch hs w d hd = T.patch hs w d hd)
    (k : ∀ {X : Siteᵒᵖ} {I : Cubeᵒᵖ} (S : Sieve X.unop) (hs) (a : Value A X I) (r),
      R.inverse S hs a r = T.inverse S hs a r) : R = T := by
  cases R
  cases T
  congr 1
  · funext X I S hs w d hd
    exact p _ _ _ _
  · funext X I S hs a r
    exact k _ _ _ _

theorem pull_id (e : IsPullback (𝟙 B) τ τ (𝟙 V)) : R.pull e = R := by
  apply ext
  · intro X I S hs w d hd
    exact R.pull_patch e hs w d hd
  · intro X I S hs a r
    exact R.pull_inverse e S hs a r

theorem pull_paste {E D : Ordinary.{u}} {β : E ⟶ A} {ρ : E ⟶ D} {δ : D ⟶ W}
    (e : IsPullback α π τ σ) (d : IsPullback β ρ π δ) :
    (R.pull e).pull d = R.pull (d.paste_horiz e) := by
  apply ext
  · intro X I S hs w x h
    apply Types.ext_of_isPullback (((d.paste_horiz e).app X).app I)
    · refine Eq.trans ?_ (R.pull_patch (d.paste_horiz e) hs w x h).symm
      exact (congrArg (atLabel α) ((R.pull e).pull_patch d hs w x h)).trans
        (R.pull_patch e _ _ _ _)
    · exact (((R.pull e).pull d).patch_over _ _ _ _).trans
        ((R.pull (d.paste_horiz e)).patch_over _ _ _ _).symm
  · intro X I S hs a r
    apply Types.ext_of_isPullback (((d.paste_horiz e).app X).app I)
    · refine Eq.trans ?_ (R.pull_inverse (d.paste_horiz e) S hs a r).symm
      exact (congrArg (atLabel α) ((R.pull e).pull_inverse d S hs a r)).trans
        (R.pull_inverse e _ _ _ _)
    · exact (((R.pull e).pull d).inverse_over _ _ _ _).trans
        ((R.pull (d.paste_horiz e)).inverse_over _ _ _ _).symm
end SquareKit.Cubical.SmoothModes.IndexedTree.Patching
