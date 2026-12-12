import SquareKit.Internal.Cubical.SmoothSectionApplication

/-! Evaluation of a dependent function on an arbitrary pullback. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {W A B M P D Q Y : Ordinary.{u}}
    {f : A ⟶ W} {i : A ⟶ B} {q : M ⟶ B}
    {s : D ⟶ P} {t : D ⟶ A} {σ : P ⟶ W}
    (e : IsPullback s t σ f)

def atSquare (e : IsPullback s t σ f) (m : P ⟶ (space f i q).left) (h : m ≫ display f i q = σ) :
    D ⟶ M :=
  e.isoPullback.hom ≫
    (read f i q (Over.mk σ) (Over.homMk m h)).val

theorem atSquare_over (m : P ⟶ (space f i q).left) (h : m ≫ display f i q = σ) :
    atSquare e m h ≫ q = t ≫ i := by
  unfold atSquare
  rw [Category.assoc, (read _ _ _ _ _).property, ← Category.assoc]
  exact congrArg (· ≫ i) (IsPullback.isoPullback_hom_snd _)

theorem atSquare_ext {m n : P ⟶ (space f i q).left}
    (h : m ≫ display f i q = σ) (k : n ≫ display f i q = σ)
    (a : atSquare e m h = atSquare e n k) : m = n := by
  have p : (Over.homMk m h : Over.mk σ ⟶ space f i q) = Over.homMk n k := by
    apply (read f i q _).injective
    apply Subtype.ext
    exact (cancel_epi e.isoPullback.hom).1 a
  exact congrArg Over.Hom.left p

theorem atSquare_exists (z : D ⟶ M) (p : z ≫ q = t ≫ i) :
    ∃ (m : P ⟶ (space f i q).left) (h : m ≫ display f i q = σ), atSquare e m h = z := by
  let r := e.isoPullback
  have b : (r.inv ≫ z) ≫ q = pullback.snd σ f ≫ i := by
    apply (cancel_epi r.hom).1
    rw [Category.assoc r.inv, Iso.hom_inv_id_assoc, p, ← Category.assoc]
    exact congrArg (· ≫ i) (IsPullback.isoPullback_hom_snd _).symm
  let m := (read f i q (Over.mk σ)).symm ⟨_, b⟩
  refine ⟨m.left, Over.w m, ?_⟩
  exact (congrArg (fun v => r.hom ≫ v.val)
    ((read f i q (Over.mk σ)).apply_symm_apply ⟨_, b⟩)).trans (r.hom_inv_id_assoc _)

theorem atSquare_pre {s' : Y ⟶ Q} {t' : Y ⟶ A} {σ' : Q ⟶ W}
    (a : IsPullback s' t' σ' f) (v : Q ⟶ P) (u : Y ⟶ D)
    (w : v ≫ σ = σ') (l : u ≫ s = s' ≫ v) (r : u ≫ t = t')
    (m : P ⟶ (space f i q).left) (h : m ≫ display f i q = σ) :
    atSquare a (v ≫ m) ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) h).trans w)) =
      u ≫ atSquare e m h := by
  let j := a.isoPullback
  let k := e.isoPullback
  let g : Over.mk σ' ⟶ Over.mk σ := Over.homMk v w
  have d : j.hom ≫ ((Over.pullback f).map g).left = u ≫ k.hom := by
    apply pullback.hom_ext <;> simp [j, k, g, Over.pullback, l, r]
  exact (congrArg (j.hom ≫ ·) (read_pre (Over.homMk m h : Over.mk σ ⟶ space f i q) g)).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) d).trans (Category.assoc _ _ _)))

theorem atSquare_congr {t' : D ⟶ A} {σ' : P ⟶ W} (a : IsPullback s t' σ' f)
    {m n : P ⟶ (space f i q).left} (h : m ≫ display f i q = σ) (k : n ≫ display f i q = σ')
    (b : t = t') (c : m = n) : atSquare e m h = atSquare a n k := by
  subst t' n σ σ'
  rfl

end SquareKit.Cubical.SmoothModes.SectionSpace
