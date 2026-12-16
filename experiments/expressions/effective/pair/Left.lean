import Foundation
import Evidence
namespace Left
section
@[local csimp] theorem choice : @supply = @clean := by funext w; simp [supply,clean]
@[noinline] def caller (w : Bits) := supply w
#selection caller for supply
end
end Left
