import Foundation
import Evidence
namespace Twice
section
@[local csimp] theorem choice : @supply = @cancel := rfl
@[noinline] def caller (w : Bits) := supply w
#selection caller for supply
end
end Twice
