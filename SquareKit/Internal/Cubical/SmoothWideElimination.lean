import SquareKit.Internal.Cubical.SmoothWideExtension
import SquareKit.Internal.Cubical.SmoothFlatElimination

/-! Use a raised local decoder as the target of ordinary Flat
elimination without raising the bound on its fibers. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Points Mixed Decoding
universe u v

namespace Mixed.Wide
theorem terminal_square (U : Ordinary.{u}) :
    IsPullback (𝟙 (raise.{u,v}.obj U)) (toUnit _) (raise.map (toUnit U))
      (terminalMap.{u,v} unitContext) := by
  refine ⟨⟨rfl⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => s.fst) (fun s => Category.comp_id _) ?_ ?_⟩⟩
  · intro s
    apply NatTrans.ext
    funext
    exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm
  · intro s m e _
    exact (Category.comp_id m).symm.trans e

def localTarget : LocalOperations (toUnit (raise.{u+1,v}.obj PatchCode.V.{u})) :=
  localUniverse.up.pull (terminal_square _)

end Mixed.Wide

namespace Flat
variable {K : Presheaf.Context.{max (u+1) v}} {A : Ordinary.{max (u+1) v}} {p : A ⟶ δ K}

theorem eliminate_wide (P : LocalOperations p) :
    Nonempty (SectionSpace.Universal (Flat.box p) (Flat.display p)
      (raise.{u+1,v}.map localMap.{u})) :=
  elimination P Wide.localTarget decoderOps.up

end Flat
end SquareKit.Cubical.SmoothModes
