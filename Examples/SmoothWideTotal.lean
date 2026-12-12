import SquareKit.Internal.Cubical.SmoothWideExchange
import SquareKit.Internal.Cubical.SmoothWideTotal
import SquareKit.Internal.Cubical.SmoothDescentSize
import Examples.SmoothExchangeTerm

/-! Level-zero fibers with level-two parameters. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothWideTotal
open CategoryTheory Limits SquareKit.Cubical SmoothModes IndexedTree Mixed Points

variable {Y X W : Ordinary.{2}} {q : Y ⟶ X} {p : X ⟶ W}
    (h : SmallFibers.{2, 0} q)
    {F : Composition p} {G : Composition q} (hF : F.Lawful) (hG : G.Lawful)

abbrev reflected := Wide.reflect.{0, 2} h hF hG

include h in
example : SmallFibers.{2, 0} (PatchInput.projection q) := SmallFibers.projection h

abbrev raisedWitness := SmoothExchangeTerm.uniform Flat.Pair.raised.{0, 2}.lawful Flat.Pair.wideRule

example {K : Presheaf.Context.{2}} {r : X ⟶ δ K} (R : LocalOperations r)
    (s : SmallFibers.{2, 0} r) (b : Bool → (δ K ⟶ X)) (hb : ∀ j, b j ≫ r = 𝟙 _) :=
  Flat.Pair.wide_instance.{0, 2} b hb R s
end Examples.SmoothWideTotal
