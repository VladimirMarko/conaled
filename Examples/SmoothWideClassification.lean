import SquareKit.Internal.Cubical.SmoothWideClassification

/-! Classify level-zero fibers over level-two parameters and test another
arbitrary change of the large parameter without choosing a fresh classifier. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothWideClassification
open CategoryTheory SquareKit.Cubical SmoothModes IndexedTree Mixed Decoding
variable {A W B V : Ordinary.{2}} {p : A ⟶ W} {q : B ⟶ V}
    {m : B ⟶ A} {s : V ⟶ W} (e : IsPullback m q p s) (h : SmallFibers.{2, 0} p)

theorem local_recovery (P : LocalOperations p) :
    let c := Wide.localFamily.{0, 2} h P
    let r := c.pre e
    r.code = s ≫ c.code ∧ r.map = m ≫ c.map ∧
      Composition.pull (Composition.up_lawful local_lawful) r.square = Composition.pull P.lawful e ∧
      localPatch.up.pull r.square = P.patch.pull e :=
  ⟨rfl, rfl, ((Wide.localFamily.{0, 2} h P).pre e).recover, ((Wide.localFamily.{0, 2} h P).pre e).patches⟩

theorem filled_recovery {F : Composition p} (hF : F.Lawful) :
    let c := Wide.filled.{0, 2} h hF
    let r := c.pre e
    r.code = s ≫ c.code ∧ r.map = m ≫ c.map ∧
      Composition.pull (Composition.up_lawful composition_lawful) r.square = Composition.pull hF e :=
  ⟨rfl, rfl, ((Wide.filled.{0, 2} h hF).pre e).recover⟩

def raisedDecoder : LocalCode decoderOps.up.{1, 2} decoderOps.up.{1, 2} :=
  Wide.localFamily.{0, 2} (SmallFibers.up (universal_small (forgetPatch ≫ underlying))) decoderOps.up
end Examples.SmoothWideClassification
