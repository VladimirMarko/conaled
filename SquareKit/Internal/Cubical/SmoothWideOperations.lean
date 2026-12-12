import SquareKit.Internal.Cubical.SmoothWideNames

/-! Compare a probe restriction and a decoder restriction after flattening. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Mixed Mixed.Decoding
universe u v
variable {A B W V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ V} {m : A ⟶ B} {n : W ⟶ V}

theorem Composition.pull_injective (e : IsPullback m p q n) [IsIso n]
    {F G : Composition q} (hF : F.Lawful) (hG : G.Lawful) (t : pull hF e = pull hG e) : F = G := by
  apply ext
  intro P L φ b
  have a : L = (L.post (inv n)).post n := by
    apply Line.ext
    intro X I x j
    exact (congrArg (fun k : V ⟶ V => atLabel k (L.val x j)) (IsIso.inv_hom_id n)).symm
  refine (project_pull e b _ a hF).symm.trans ?_
  rw [t]
  exact project_pull _ _ _ _ hG

namespace Mixed.Wide
variable {P : Ordinary.{u}} {A W : Ordinary.{max (u+1) v}}
    {p : A ⟶ W} (hp : SmallFibers.{max (u+1) v, u} p)
    (s : raise.{u, max (u+1) v}.obj P ⟶ W)

theorem input_comp {F : Composition p} (hF : F.Lawful) :
    Composition.pull (Composition.pull_lawful hF (Wide.square hp s)) (aligned hp s) =
      Composition.up (Composition.up_lawful (view hp s hF).lawful) := by
  rw [Composition.pull_paste, ← Composition.up_twice]
  refine (Composition.pull_paste hF (input hp s) (flatten_square.{u, u+1, v} _)).symm.trans ?_
  congr 1
  exact (Composition.lower_up (Composition.pull_lawful hF (input hp s))).symm

theorem input_patch (R : Patching (Projection.ofMap p)) :
    (R.pull (Wide.square hp s)).pull (aligned hp s) = ((R.pull (input hp s)).lower.up.{u, u+1}).up := by
  rw [Patching.pull_paste, ← Patching.up_twice, Patching.lower_up, Patching.pull_paste]
  rfl
end Mixed.Wide
end SquareKit.Cubical.SmoothModes
