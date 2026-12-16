import Applications.Stack.StreamBlocks
import Applications.FRP.ReactiveConsumers

set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks
open FRPSpec.Reactive in
theorem synchronous : (clock jointSeed jointBody).realize meaning = jointMachine := by
  rw [clock_correct, joint_correct]
  rfl

end StreamBlocks
