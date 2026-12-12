import SquareKit.Internal.Cubical.SmoothPullbackDescent
import SquareKit.Internal.Cubical.SmoothPatchMaps
import SquareKit.Internal.Cubical.SmoothPatchComposition

/-! Patch inputs and covered elements commute with arbitrary pullbacks. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {M W A V : Ordinary.{u}}
    {α : A ⟶ M} {π : A ⟶ V} {p : M ⟶ W} {σ : V ⟶ W}
    (e : IsPullback α π p σ)

namespace PatchInput
def change (e : IsPullback α π p σ) (x : PatchInput π X I) : PatchInput p X I :=
  ⟨x.sieve, x.covers, atLabel σ x.base, Descent.map α x.data, Patching.over_map e.w x.over⟩

def changeMap (e : IsPullback α π p σ) : all π ⟶ all p :=
  transformation (P := all π) (W := all p) (change e) (by
    intro X Y I J x f k
    erw [move_eq, move_eq]
    exact ext rfl (label_move σ x.base f k).symm (by intros; rfl))

theorem change_square : IsPullback (changeMap e) (projection π) (projection p) σ := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · rintro ⟨S, hs, w, d, hd⟩ ⟨T, ht, v, g, hg⟩ ⟨u, h⟩
    change w = v at h
    have r : S = T := congrArg (fun a : PatchInput p X I => a.sieve) u
    subst T v
    have aux {x y : PatchInput p X I} (a : x = y) : HEq x.data y.data := by subst y; rfl
    have q : Descent.map α d = Descent.map α g := eq_of_heq (aux u)
    have j := Descent.above_unique e w hd hg q
    subst g
    rfl
  · intro x v h
    have a : PatchOver (Projection.ofMap p) (atLabel σ v) x.data := by
      rw [← show x.base = atLabel σ v from h]
      exact x.over
    refine ⟨⟨x.sieve, x.covers, v, Descent.above e v x.data a, Descent.above_over e v x.data a⟩, ?_, rfl⟩
    refine ext rfl h.symm ?_
    intro J k Y Z f hf hg c hc
    exact congrArg (fun b => Descent.get b k f hf c hc) (Descent.above_map e v x.data a)

end PatchInput

namespace Covered
abbrev projection (p : M ⟶ W) := forget M ≫ p

theorem post_square (α : A ⟶ M) : IsPullback (postMap α) (forget A) (forget M) α := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  exact ⟨rfl, fun _ _ h => Covered.ext (congrArg (fun a : Covered M X I => a.sieve) h.1) h.2,
    fun x a h => ⟨⟨x.sieve, x.covers, a⟩, Covered.ext rfl h.symm, rfl⟩⟩

include e in
theorem change_square : IsPullback (postMap α) (projection π) (projection p) σ :=
  (post_square α).paste_vert e

theorem unit_change : unitMap π ≫ PatchInput.changeMap e = postMap α ≫ unitMap p := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  refine PatchInput.ext rfl (Patching.square e.w x.val).symm ?_
  intro J k Y Z f hf hg c hc
  exact label_move α x.val (f ≫ c.path) k

end Covered
end SquareKit.Cubical.SmoothModes
