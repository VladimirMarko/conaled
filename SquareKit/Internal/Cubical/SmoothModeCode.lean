import SquareKit.Internal.Cubical.SmoothNativeCode
import SquareKit.Internal.Cubical.SmoothConstructorCode
import SquareKit.Internal.Cubical.SmoothExchangeTerm
import SquareKit.Internal.Cubical.SmoothCrispExchange

/-! Actual codes in each direction, with the rule for exchange over the pair of points. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits Points Mixed Mixed.Decoding ConstructorSpace Presheaf
universe u
namespace Points
abbrev fromLocal := code local_bound.{u} local_lawful
abbrev fromFilled := code (universal_small underlying.{u}) composition_lawful
abbrev fromNative := codiscreteCode (𝟙 smallFamilyCodes.{u})
abbrev rawNative := constantCode (𝟙 smallFamilyCodes.{u})
end Points

namespace Flat
variable {K : Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    (s : SmallFibers.{u+1, u} p) {F : Composition p} (hF : F.Lawful)

def operations : LocalOperations (display p) := ⟨_, filled hF, patch p⟩
def rawCode := classifyFilled (raw_small s) (lawful hF)
def localCode := classifyLocal (small s) (operations hF)

theorem boundAtPair : SmallFibers.{u+1, u} (Pair.display localMap) :=
  SmallFibers.pull local_bound.{u} (Pair.square localMap)
abbrev filledAtPair := Composition.pull_lawful local_lawful.{u} (Pair.square localMap)
def ruleCode := classifyLocal (exchange_bound boundAtPair.{u} (Pair.ends localMap))
  (exchangeOps (Pair.over localMap) filledAtPair)
end Flat
end SquareKit.Cubical.SmoothModes
