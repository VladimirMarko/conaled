import Installed
import Source
import Intent
namespace Segment
open Projects.P_Client

/-- The compiler result concerns the submitted expression even on failure
of the independent specification. -/
theorem assessment :
    Correct ↔ ∀ x y z, submitted.word x y z = requested.word x y z :=
  correct_iff submitted.word fun s x y z =>
    (installed s _ _ _).trans (submitted.square s x y z)

end Segment
