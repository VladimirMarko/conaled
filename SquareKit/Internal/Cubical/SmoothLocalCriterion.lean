import SquareKit.Internal.Cubical.SmoothUnitInputs

/-! A uniform inverse of the descent unit over the varying sieve
recovers the chosen kind of patch structure. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.PatchInput
open CategoryTheory IndexedTree
universe u
variable {M W : Ordinary.{u}} {q : M ⟶ W}

def fromInverse {m : all q ⟶ Covered.all M}
    (v : VerticalInverse (retain q) (Covered.postMap q) m) (h : v.inv = Covered.unitMap q) :
    Patching (Projection.ofMap q) :=
  Patching.ofMaps (m ≫ Covered.forget M) (v.right.post (Covered.forget M))
    (congrArg (· ≫ Covered.forget W) v.over)
    (fun x z => congrArg (atLabel (Covered.forget W)) (v.right_over x z))
    (by
      change v.right.atEnd false ≫ Covered.forget M = _
      rw [v.right_start, h, Category.assoc])
    (by
      change v.right.atEnd true ≫ Covered.forget M = _
      rw [v.right_finish, Category.id_comp])

theorem fromInverse_unitInverse (R : Patching (Projection.ofMap q)) {F : Composition q}
    (hF : F.Lawful) : fromInverse (unitInverse R hF) rfl = R :=
  Patching.ext (by intros; rfl) (by intros; rfl)

theorem locality {F : Composition q} (hF : F.Lawful) :
    Nonempty (Patching (Projection.ofMap q)) ↔
      ∃ (m : all q ⟶ Covered.all M) (v : VerticalInverse (retain q) (Covered.postMap q) m),
        v.inv = Covered.unitMap q :=
  ⟨fun ⟨R⟩ => ⟨_, unitInverse R hF, rfl⟩, fun ⟨_, v, h⟩ => ⟨fromInverse v h⟩⟩
end SquareKit.Cubical.SmoothModes.PatchInput
