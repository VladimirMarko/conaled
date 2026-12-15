import ExportCode
import Program

namespace WordVM
theorem exact_code : program = emit executable := rfl

theorem result (x y w : Bits) :
    request program x y w = some ((((x ++ y) ++ x) ++ (x ++ y)), w) := by
  rw [exact_code]
  exact link x y w
end WordVM
