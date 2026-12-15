import Observe
import Examples.ProbabilityCorrelation

namespace SingleDraw
open Projects.P_TapeExample Examples.ProbabilityCorrelation
open scoped ENNReal

theorem shared_mass :
    (hits user_shared [false,true] : ℝ≥0∞) / 4 = shared {(false,true)} := by
  rw [shared_count, shared_off_diagonal]
  simp

theorem twice_mass :
    (hits user_twice [false,true] : ℝ≥0∞) / 4 = independent {(false,true)} := by
  rw [twice_count, independent_off_diagonal]
  simp

end SingleDraw
