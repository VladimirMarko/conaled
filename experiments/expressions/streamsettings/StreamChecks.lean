import StreamBridge
import StreamClient
import ControlsPull
import JointPull

set_option autoImplicit false
set_option warningAsError true

namespace Reading
open StreamBlocks StreamBlocks.Pull Progress.Sequence ClockLaw

open FirstOrderCompiler

private def detour : Equation.Proof axiomAt edge :=
  Equation.two (.trans edge.lhs edge.rhs edge.rhs) witness
    (Equation.two (.trans edge.rhs edge.lhs edge.rhs)
      (Equation.one (.symm edge.lhs edge.rhs) witness) witness)

private theorem different_witness : detour ≠ witness := by
  intro h
  have e : 6 = 2 := congrArg (fun d : Equation.Proof axiomAt edge =>
    (Equation.used d).length) h
  contradiction

private theorem same_claim (m : Model R) : Equation.Holds m.evalOp edge :=
  Equation.sound m.evalOp m.valid detour

private theorem wheel_edge (a b : R) :
    wheel.plus b (wheel.advance a) = wheel.advance (wheel.plus a b) :=
  wheel.project a b

private theorem same_lowering (u v : Nat) :
    lower explicitWheel edge.lhs [] (residue u) (residue v) () =
      (residue (lower clock edge.lhs [] u v ()).1,()) :=
  reduce.transport [] u v () ()

private theorem compiled_dial (u v : Nat) :
    (lower wheel edge.lhs [] (residue u) (residue v) ()).1 =
      wheel.advance (residue (total (u,v))) := by
  rw [compiled]
  exact congrArg wheel.advance (reduce.plus u v).symm

private theorem ordinary (ns : List Nat) :
    deliver (Pull.generate small) ns = (monitor CounterZip.start ns).1 := by
  unfold deliver monitor
  rw [Pulls.history,Pulls.history]
  exact congrArg Prod.fst (Pull.replay CounterZip.start ns.sum)

private theorem identical (ns : List Nat) :
    deliver (Pull.generate source) ns = deliver (Pull.generate small) ns := by
  unfold deliver
  rw [Pull.history,interrupted]
  rfl

private theorem selection : (Provider.twin.offer).selected = small := rfl

private theorem distinct :
    JointPull.inspect (Pull.generate source) = JointPull.large ∧
    JointPull.inspect (Pull.generate small) = JointPull.small ∧
    JointPull.large.state ≠ JointPull.small.state :=
  ⟨JointPull.full_bill,JointPull.reduced_bill,by decide⟩

private theorem transfer : evidence .rapid = (false,3,4) := rfl

private theorem unchanged_right (ns : List Nat) :
    deliver (Pull.generate changed.base) ns =
    deliver (Pull.generate changed.selected) ns := by
  unfold deliver
  rw [Pull.history]
  exact (congrArg Prod.fst (small_replay changed.base changed.left.select.2
    changed.right.select.2 ns)).symm

private theorem mapped :
    meaning display (view small.beginAt) =
      SquareKit.PartialSpine.Observations.map readout source.ideal := external.2

private theorem first_tick :
    prices .twin = (105,91) ∧ prices .rapid = (119,119) := ⟨rfl,rfl⟩

private theorem changed_image :
    changed.selected = optimize changed.base (retainLoop (rapid 2).rich) (side 3) :=
  fallback.1

private theorem counterexample :
    ¬ ∃ f : Nat → Nat, ∀ z, f (total z) = total (applyTo changed.left.rich.update z) :=
  obstruction.2.2.2

private theorem no_bound : ¬ ∃ p : R → Bool, ∀ n, p (residue n) = decide (n < 6) := by
  rintro ⟨p,h⟩
  exact stop_fails p h

private theorem saved (ns : List Nat) :
    (ns.foldl (Pulls.resume (sticky (Pull.generate small).step))
      ([],some (Pull.generate small).beginAt)).2 =
    ((ns.foldl (Pulls.resume (sticky source.tick)) ([],some source.beginAt)).2.map
      (projectAt source (side 2) (side 3))) :=
  congrArg Prod.snd (interrupted ns)

private theorem rapid_control : execute .rapid = [(0,0),(2,3)] := by decide

#eval execute .twin
#eval execute .rapid
#eval prices .twin
#eval prices .rapid
#eval alternate

end Reading
