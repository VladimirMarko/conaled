import SquareKit.Internal.Cubical.SmoothPullbackPatch

/-! Lift coherent descent along a pullback with prescribed base. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {S : Sieve X.unop}
variable {A B W V : Ordinary.{u}} {α : A ⟶ B} {σ : W ⟶ V} {π : A ⟶ W} {τ : B ⟶ V}
    (e : IsPullback α π τ σ) (w : Value W X I) (d : Descent B S I)
    (h : PatchOver (Projection.ofMap τ) (atLabel σ w) d)

namespace Descent
open Patching
def above : Descent A S I where
  get {_} k {_ _} f hf c hc := pair e (d.get k f hf c hc) (move w (f ≫ c.path) k)
    ((h k f hf c hc).trans (label_move σ w _ _).symm)
  natural {J K} k l {_ Z} f hf c hc := by
    apply Types.ext_of_isPullback ((e.app Z).app K)
    · refine ((α.app Z).naturality_apply l _).trans ?_
      change (B.obj Z).map l (atLabel α _) = atLabel α _
      erw [pair_left e,d.natural,pair_left e]
    · refine ((π.app Z).naturality_apply l _).trans ?_
      change (W.obj Z).map l (atLabel π _) = atLabel π _
      erw [pair_right e,pair_right e,Chain.path_subst]
      unfold move
      rw [(W.obj Z).map_comp]
      rfl
  omit_zero {J} k {_ Z _ U} f hf {_ _} hc hd {_ g} r := by
    apply Types.ext_of_isPullback ((e.app Z).app J)
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality g) J) _).symm
      change atLabel α _ = (B.map g).app J (atLabel α _)
      erw [pair_left e,pair_left e,d.omit_zero k f hf hc hd r]
    · refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app (π.naturality g) J) _).symm
      change atLabel π _ = (W.map g).app J (atLabel π _)
      erw [pair_right e,pair_right e]
      exact (unit S w).omit_zero k f hf hc hd r

theorem above_over : PatchOver (Projection.ofMap π) w (above e w d h) := by
  intro J k Y Z f hf c hc
  exact pair_right e _ _ ((h k f hf c hc).trans (label_move σ w _ _).symm)

theorem above_map : map α (above e w d h) = d := by
  apply Descent.ext
  funext J k Y Z f hf c hc
  exact pair_left e _ _ ((h k f hf c hc).trans (label_move σ w _ _).symm)

include e in
theorem above_unique {c a : Descent A S I} (hc : PatchOver (Projection.ofMap π) w c)
    (ha : PatchOver (Projection.ofMap π) w a) (m : map α c = map α a) : c = a := by
  apply Descent.ext
  funext J k Y Z f hf b hb
  apply Types.ext_of_isPullback ((e.app Z).app J)
  · exact congrArg (fun t => Descent.get t k f hf b hb) m
  · exact (hc _ _ _ _ _).trans (ha _ _ _ _ _).symm
end Descent

theorem Descent.map_compose (l : A ⟶ B) (p : B ⟶ V) (a : Descent A S I) :
    Descent.map (l ≫ p) a = Descent.map p (Descent.map l a) := rfl
end SquareKit.Cubical.SmoothModes
