import Routes
import Baseline

namespace PlainRoute
open CategoryTheory CategoryTheory.Limits SquareKit.LocallyConstantSheaf
open Examples.ConstantSheafStreams StreamTransport

def source : Progress.Coalgebra Twin.State Bool :=
  Progress.mapCoalgebra (fun s => s.1.testBit 0) Twin.step

theorem paired_unfold : Commutes readers Bool source := commutes _ _ _
theorem paired_power : Power readers Bool Nat := paired Nat
theorem paired_final : Final readers Bool := (transfers _ _).mpr paired_power

theorem window (n : Nat) : Power (delta space) Bool (Fin n) := finite n
theorem sheaf_unfold : Commutes (delta space) Bool source := commutes _ _ _
theorem fails : ¬ Power (delta space) Bool Nat := obstruction
theorem no_final : ¬ Final (delta space) Bool := fun h => fails ((transfers _ _).mp h)
end PlainRoute
