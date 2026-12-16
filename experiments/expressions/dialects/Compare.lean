import Ordinary
import Surface

namespace Comparison

theorem keep : @Surface.decl0 = @Baseline.keep := rfl
theorem eliminate : @Surface.decl1 = @Baseline.J := rfl
theorem compute : @Surface.decl2 = @Baseline.jBeta := rfl
theorem twice : @Surface.decl3 = @Baseline.v := rfl
theorem again : @Surface.decl4 = @Baseline.again := rfl
theorem loop : @Surface.decl5 = @Baseline.loop := rfl

end Comparison
