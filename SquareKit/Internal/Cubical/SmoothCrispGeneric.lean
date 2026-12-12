import SquareKit.Internal.Cubical.SmoothCrispRules

/-! Specialize the initial type and motive to a given local universe. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points Mixed.Decoding
universe u
section
variable {A K : Presheaf.Context.{u}} {p : A ⟶ K}
    {F : Composition (StageFilling.delta p)} (hF : F.Lawful)
    {g : δ K ⟶ unitContext} {G : Composition g} (hG : G.Lawful)
    {D M : Ordinary.{u}} {q : M ⟶ D} (Q : LocalOperations q) (U : LocalOperations (toUnit D))

abbrev afterMotive := Composition.total_lawful (motiveFilled hF U) hG

def atMotive (θ : δ (V p) ⟶ D) :=
  (inductionRule hF Q θ hG, betaRule hF Q θ hG)

def forType := atMotive (p := first p D) (firstFilled hF D)
  (afterMotive hF hG U) Q (motive p D)
end

variable {A W D M : Ordinary.{u}} {p : A ⟶ W} (P : LocalOperations p)
    (S : LocalOperations (toUnit W)) {q : M ⟶ D}
    (Q : LocalOperations q) (U : LocalOperations (toUnit D))

abbrev start := (Flat.Pair.stagesAt P.lawful).compose_lawful
abbrev root := (Flat.Pair.stagesAt S.lawful).compose_lawful
def rules := forType (p := p.app here) (start P) (root S) Q U

def both := rules decoderOps.{u} localUniverse decoderOps.{u} localUniverse
def ruleCode := classifySuccessor both.{u}.1.operations
def computationCode := classifySuccessor both.{u}.2.operations
end SquareKit.Cubical.SmoothModes.Crisp
