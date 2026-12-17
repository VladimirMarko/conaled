import Intent

namespace Segment
open Projects.P_Client

theorem misplaced (s : Word) (x y z : Summary s) :
    user_link s x y z = y * (z * x) := rfl

theorem fails : ¬Correct := refuted (by decide)

theorem hidden : probe missing = desired missing := by decide

end Segment
