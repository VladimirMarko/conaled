import SquareKit.Internal.Cubical.SmoothFilledUniverse
import SquareKit.Internal.Cubical.SmoothDisplayCode
import SquareKit.Internal.Cubical.SmoothConstructorSpace
import SquareKit.Internal.Cubical.SmoothProductSquare

/-! Classify dependent sums and products once at the context of two codes. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.ConstructorSpace
open CategoryTheory Limits IndexedTree Mixed Mixed.Decoding
universe u
variable {E U D V : Ordinary.{u+1}} {p : E ⟶ U} {q : D ⟶ V}
    (hp : SmallFibers.{u+1, u} p) (hq : SmallFibers.{u+1, u} q)
    {F : Composition p} {G : Composition q} (hF : F.Lawful) (hG : G.Lawful)
    (P : LocalOperations p) (Q : LocalOperations q)

include hp hq in
theorem sum_bound : SmallFibers.{u+1, u} (second p q ≫ first p V) :=
  SmallFibers.comp (hq.pull (right p q)) (hp.pull (left p V))

include hp hq in
theorem product_bound : SmallFibers.{u+1, u} (SectionSpace.display (first p V) (𝟙 _) (second p q)) :=
  SectionSpace.small_fibers _ (hp.pull (left p V)) (hq.pull (right p q))

def filledSum := classifyFilled (sum_bound hp hq)
  (Composition.total_lawful (Composition.pull_lawful hG (right p q)) (Composition.pull_lawful hF (left p V)))

def filledProduct := classifyFilled (product_bound hp hq)
  (SectionSpace.compose_lawful _ (Composition.pull_lawful hF (left p V))
    (Composition.pull_lawful hG (right p q)))

def localSum := classifyLocal (sum_bound hp hq)
  ((P.pull (left p V)).sum (Q.pull (right p q)))

def localProduct := classifyLocal (product_bound hp hq)
  ((Q.pull (right p q)).product (𝟙 _) (Composition.pull_lawful hF (left p V)))

abbrev sigmaFilled := filledSum (universal_small underlying.{u}) (universal_small underlying)
  composition_lawful composition_lawful
abbrev piFilled := filledProduct (universal_small underlying.{u}) (universal_small underlying)
  composition_lawful composition_lawful
theorem local_bound : SmallFibers.{u+1, u} localMap := universal_small (forgetPatch.{u} ≫ underlying)
abbrev sigmaLocal := localSum local_bound.{u} local_bound decoderOps decoderOps
abbrev piLocal := localProduct local_bound.{u} local_bound local_lawful decoderOps
abbrev piMixed := localProduct (universal_small underlying.{u}) local_bound composition_lawful decoderOps
end SquareKit.Cubical.SmoothModes.ConstructorSpace
