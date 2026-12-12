import SquareKit.Internal.Cubical.SmoothRaiseComposition
import SquareKit.Internal.Cubical.SmoothRaisePatch

/-! Raising and lowering operations commute with pulling back along
a raised square. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u v
variable {A B W V : Ordinary.{u}} {α : A ⟶ B} {π : A ⟶ W} {τ : B ⟶ V} {σ : W ⟶ V}
    (e : IsPullback α π τ σ)

namespace Composition
theorem lower_pull {G : Composition (raise.{u,v}.map τ)} (hG : G.Lawful) :
    (pull hG (raise_square e)).lower = pull (lower_lawful hG) e := by
  apply ext
  intro P L φ b
  apply e.hom_ext
  · rw [pull_label (lower_lawful hG)]
    exact congrArg lowerMap (pull_label hG (raise_square e) b.up)
  · rw [pull_base (lower_lawful hG)]
    exact congrArg lowerMap (pull_base hG (raise_square e) b.up)

theorem up_pull {F : Composition τ} (hF : F.Lawful) :
    up.{u,v} (pull_lawful hF e) = pull (up_lawful hF) (raise_square e) := by
  have d : (pull (up_lawful.{u,v} hF) (raise_square e)).lower = pull hF e := by
    rw [lower_pull]
    have h {G : Composition τ} (hG : G.Lawful) (g : G = F) : pull hG e = pull hF e := by
      subst G
      rfl
    exact h _ (up_lower hF)
  have k {G : Composition π} (hG : G.Lawful) (v : G = pull hF e) :
      up.{u,v} hG = up (pull_lawful hF e) := by
    subst G
    rfl
  exact (k (lower_lawful (pull_lawful (up_lawful hF) (raise_square e))) d).symm.trans
    (lower_up (pull_lawful (up_lawful hF) (raise_square e)))
end Composition

namespace IndexedTree.Patching
theorem lower_pull (R : Patching (Projection.ofMap (raise.{u,v}.map τ))) :
    (R.pull (raise_square e)).lower = R.lower.pull e := by
  apply ext
  · intro X I S hs w x h
    apply Types.ext_of_isPullback ((e.app X).app I)
    · refine Eq.trans ?_ (R.lower.pull_patch e hs w x h).symm
      exact congrArg ULift.down (R.pull_patch (raise_square e) hs (ULift.up w) (upData x)
        (fun {_} k {_ _} f hf c hc => congrArg ULift.up (h k f hf c hc)))
    · exact ((R.pull (raise_square e)).lower.patch_over _ _ _ _).trans
        ((R.lower.pull e).patch_over _ _ _ _).symm
  · intro X I S hs a r
    apply Types.ext_of_isPullback ((e.app X).app I)
    · refine Eq.trans ?_ (R.lower.pull_inverse e S hs a r).symm
      exact congrArg ULift.down (R.pull_inverse (raise_square e) S hs (ULift.up a) r)
    · exact ((R.pull (raise_square e)).lower.inverse_over _ _ _ _).trans
        ((R.lower.pull e).inverse_over _ _ _ _).symm

theorem up_pull (R : Patching (Projection.ofMap τ)) :
    up.{u,v} (R.pull e) = R.up.pull (raise_square e) :=
  congrArg up (lower_pull e (up.{u,v} R)).symm
end IndexedTree.Patching
end SquareKit.Cubical.SmoothModes
