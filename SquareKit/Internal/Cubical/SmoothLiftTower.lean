import SquareKit.Internal.Cubical.SmoothRaiseCode

/-! Compare two successive level raises with one raise to the common level. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u v w
variable {A W : Ordinary.{u}} {p : A ⟶ W}

def flatten (A : Ordinary.{u}) :
    raise.{max u v, w}.obj (raise.{u, v}.obj A) ≅ raise.{u, max v w}.obj A where
  hom := transformation (fun x => ULift.up x.down.down) (fun _ _ _ => rfl)
  inv := transformation (fun x => ULift.up (ULift.up x.down)) (fun _ _ _ => rfl)
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem flatten_square (p : A ⟶ W) :
    IsPullback (flatten.{u, v, w} A).hom (raise.map (raise.map p)) (raise.map p) (flatten W).hom :=
  IsPullback.of_horiz_isIso ⟨rfl⟩

namespace Composition
variable {F : Composition p} (hF : F.Lawful)
include hF in
theorem lower_twice :
    (pull (up_lawful hF) (flatten_square.{u, v, w} p)).lower.lower = F := by
  refine Eq.trans ?_ (up_lower.{u, max v w} hF)
  apply ext
  intro P L φ b
  have t := pull_label (up_lawful hF) (flatten_square.{u, v, w} p) b.up.up
  have r := (up_lawful.{u, max v w} hF).uniform _ _ b.up (flatten.{u, v, w} P).hom
  exact congrArg (fun f => lowerMap ((flatten.{u, v, w} P).inv ≫ f)) (t.trans r)

theorem lower_injective {G H : Composition (raise.{u, v}.map p)}
    (hG : G.Lawful) (hH : H.Lawful) (l : G.lower = H.lower) : G = H := by
  have t {M N : Composition p} (hM : M.Lawful) (hN : N.Lawful) (e : M = N) :
      up.{u, v} hM = up hN := by subst M; rfl
  exact (lower_up hG).symm.trans ((t _ _ l).trans (lower_up hH))

theorem up_twice :
    pull (up_lawful hF) (flatten_square.{u, v, w} p) = up (up_lawful hF) := by
  apply lower_injective (pull_lawful _ _) (up_lawful _)
  rw [up_lower]
  apply lower_injective (lower_lawful (pull_lawful _ _)) (up_lawful _)
  rw [lower_twice, up_lower]
end Composition

theorem IndexedTree.Patching.up_twice (R : Patching (Projection.ofMap p)) :
    R.up.pull (flatten_square.{u, v, w} p) = R.up.up := by
  apply Patching.ext
  · intro X I S hs z d hd
    exact congrArg (atLabel (flatten.{u, v, w} A).inv)
      (Patching.pull_patch R.up (flatten_square.{u, v, w} p) hs z d hd)
  · intro X I S hs a s
    exact congrArg (atLabel (flatten.{u, v, w} A).inv)
      (Patching.pull_inverse R.up (flatten_square.{u, v, w} p) S hs a s)

def LocalOperations.flattenCode (P : LocalOperations p) :
    LocalCode (P.up.{u, v}).up.{max u v, w} P.up.{u, max v w} :=
  ⟨⟨_, _, flatten_square.{u, v, w} p, Composition.up_twice P.lawful⟩, P.patch.up_twice⟩
end SquareKit.Cubical.SmoothModes
