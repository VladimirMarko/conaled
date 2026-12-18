import PacketRoute
import SizeRoute

set_option autoImplicit false
set_option warningAsError true
namespace Realize
open Segment Promises Examples.JointChoices Examples.ExecutionChoices
open OracleComputation FirstOrderCompiler

/-- The accountable choice is shared between the checkpoint, code and bill. -/
structure Solution (turn : Bool) (k : Provider) (l : Limits) where
  wiring : Expr
  count : Choice
  order : keys (decode k wiring) = goal turn
  fits : Within l count

variable {turn : Bool} {k : Provider} {l : Limits}

theorem meets (a : Solution turn k l) (i : Packet) (hi : Tagged i) :
    let w := run (decode k a.wiring) i
    Fields (input turn i) w ∧
    OracleComputation.eval twice (source a.count.val.1) i.x.length =
      Part.some (boundary a.count.val.2 i.x.length) ∧
    OracleComputation.eval twice (code a.count) i.x.length = Part.some w.length ∧
    Costed a.count i.x.length l.calls ∧ size a.count ≤ l.tokens ∧
    (l.reader = none ∨ l.reader = some a.count.val.2) := by
  have hw := realizes a.order i
  have hz := linked a.count i.x.length
  refine ⟨hw,hz.1,?_,(budget_iff ..).mpr a.fits.2.1,a.fits.1,a.fits.2.2⟩
  rw [(reader ..).mp hw,size_eq turn i hi]
  exact hz.2

theorem ordinary (a : Solution turn k l) (s : Word) (i : Packet)
    (t : List Ty) (tail : StackMachine.Stack (Summary s) t) :
    execute k (decode k a.wiring) s (read s i.x) (read s i.y) (read s i.z) t tail =
      (read s (directWord turn i),tail) := by
  rw [projected]
  exact congrArg (fun w => (read s w,tail)) ((reader ..).mp (realizes a.order i))

theorem backward_law (a : Solution turn k l) (s : Word) (i : Packet) :
    a.wiring.fold (k.op s) (read s i.x) (read s i.y) (read s i.z) =
      read s (directWord turn i) := by
  rw [physical,Expr.square]
  exact congrArg (read s) ((reader ..).mp (realizes a.order i))

end Realize
