import SquareKit.Internal.Cubical.SmoothCurryTerm
import SquareKit.Internal.Cubical.SmoothModeCode
import SquareKit.Internal.Cubical.SmoothLiftCode

/-! Quantify over a crisp code and its two crisp elements in one dependent tuple. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes

open CategoryTheory Limits IndexedTree Points Mixed Mixed.Decoding
universe u
namespace Flat.Pair
variable {A W : Ordinary.{u}} {p : A ⟶ W}

theorem index_square (p : A ⟶ W) : IsPullback (StageFilling.delta (endpoint p true))
    (StageFilling.delta (endpoint p false)) (raw.map p) (raw.map p) :=
  IsPullback.of_forall_isPullback_app fun _ => (IsPullback.of_hasPullback _ _).flip

def stagesAt {F : Composition p} (hF : F.Lawful) : StageFilling (raw.map p) :=
  StageFilling.constant (p.app here) ((F.toStages hF).op here) ((F.toStages hF).lawful here)

abbrev tuple {F : Composition p} (hF : F.Lawful) {G : Composition (toUnit W)} (hG : G.Lawful) :=
  Composition.total_lawful (Composition.pull_lawful (stagesAt hF).compose_lawful (index_square p))
    (Composition.total_lawful (stagesAt hF).compose_lawful (stagesAt hG).compose_lawful)

abbrev parameter := δ (context localMap.{u})
abbrev arguments := tuple local_lawful.{u} localUniverse.lawful
abbrev proofFamily := exchangeOps (over localMap.{u}) filledAtPair
abbrev ruleOps := proofFamily.{u}.product (𝟙 _) arguments

end Flat.Pair

def Mixed.Decoding.classifySuccessor {M D : Ordinary.{u+1}} {q : M ⟶ D} (Q : LocalOperations q) :=
  classifyLocal.{u+1}
    (SmallFibers.up.{u+1, u+1, u+2} (p := q) (fun {_ _} _ => small_self _)) Q.up

def Flat.Pair.successor := classifySuccessor Flat.Pair.ruleOps.{u}
end SquareKit.Cubical.SmoothModes
