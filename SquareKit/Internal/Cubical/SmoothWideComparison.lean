import SquareKit.Internal.Cubical.SmoothWideOperations

/-! The outer square after aligning lifts is the raised small decoding square. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Mixed.Wide
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree SplitPresheaf
open RepresentableClassification
universe u v
variable {P Q : Ordinary.{u}} {A W : Ordinary.{max (u+1) v}}
    {p : A ⟶ W} (hp : SmallFibers.{max (u+1) v, u} p)
    (s : raise.{u, max (u+1) v}.obj P ⟶ W) (t : Q ⟶ P)
    {S : System.{u} (Site × Cube)} (e : S.dataFunctor ⟶ PresheafFamily.system.dataFunctor)
    (D : S.Data (flat.obj P))

open Decoding
variable {B V : Ordinary.{u+1}} {q : B ⟶ V}
    {α : raise.{u, u+1}.obj (total hp s) ⟶ B}
    {σ : raise.{u, u+1}.obj (presentation.functor.obj (flat.obj P)) ⟶ V}
    (k : IsPullback α (raise.map (display (family hp s))) q σ)
    (l : IsPullback ((flatten.{u, u+1, v} _).inv ≫ raise.{u+1, v}.map α) (raise.map (proj hp s))
      (raise.map q) ((align.{u, v} P).inv ≫ raise.{u+1, v}.map σ))

theorem compare_comp {G : Composition q} (hG : G.Lawful) :
    Composition.pull (Composition.pull_lawful (Composition.up_lawful hG) l) (aligned hp s) =
      Composition.up (Composition.pull_lawful hG k) := by
  rw [Composition.pull_paste, Composition.up_pull]
  apply comp_pull_eq
  · exact Iso.hom_inv_id_assoc _ _
  · exact Iso.hom_inv_id_assoc _ _

theorem compare_patch (R : Patching (Projection.ofMap q)) :
    (R.up.pull l).pull (aligned hp s) = (R.pull k).up := by
  rw [Patching.pull_paste, Patching.up_pull]
  apply patch_pull_eq
  · exact Iso.hom_inv_id_assoc _ _
  · exact Iso.hom_inv_id_assoc _ _

theorem compare {F : Composition p} (hF : F.Lawful) {G : Composition q} (hG : G.Lawful)
    (r : Composition.pull hG k = Composition.up (view hp s hF).lawful) :
    Composition.pull hF (Wide.square hp s) = Composition.pull (Composition.up_lawful hG) l := by
  apply Composition.pull_injective (aligned hp s) (Composition.pull_lawful _ _) (Composition.pull_lawful _ _)
  refine (input_comp hp s hF).trans (Eq.trans ?_ (compare_comp hp s k l hG).symm)
  apply Composition.lower_injective (Composition.up_lawful _) (Composition.up_lawful _)
  exact (Composition.up_lower _).trans (r.symm.trans (Composition.up_lower _).symm)

theorem compare_local (R : Patching (Projection.ofMap p)) (T : Patching (Projection.ofMap q))
    (r : T.pull k = (R.pull (input hp s)).lower.up) :
    R.pull (Wide.square hp s) = T.up.pull l := by
  apply Patching.ext_of_pulls
  intro X I w
  let z := atLabel (align.{u, v} P).inv (X := X) (I := I) w
  refine ⟨_, _, _, _, _, aligned hp s, z, ?_, ?_⟩
  · exact congrArg (fun f => atLabel f w) (Iso.inv_hom_id (align.{u, v} P))
  exact (input_patch hp s R).trans ((congrArg Patching.up r.symm).trans (compare_patch hp s k l T).symm)
end SquareKit.Cubical.SmoothModes.Mixed.Wide
