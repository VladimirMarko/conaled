import Intent

namespace Segment
open Projects.P_Client

theorem misplaced (s : Word) (x y z : Summary s) :
    user_link s x y z = (x * y) * z := rfl

theorem reading (s x y z : Word) :
    user_link s (read s x) (read s y) (read s z) = read s ((x ++ y) ++ z) :=
  (congrArg (· * read s z) (carry_read s x y)).trans (carry_read s (x ++ y) z)

theorem fails : ¬Correct := by
  intro good
  have h := (correct_iff _ reading).mp good a b c
  exact (by decide : (a ++ b) ++ c ≠ c ++ (a ++ b)) h

theorem visible : probe separating ≠ desired separating := by
  rw [probe, desired, reading, ← roll_read separating c (a ++ b),
    ← carry_read separating c (a ++ b)]
  exact fun h => (by decide : (a ++ b) ++ c ≠ c ++ (a ++ b)) ((detects c (a ++ b)).mp h)

theorem hidden : probe missing = desired missing := by
  rw [probe, desired, reading, ← roll_read missing c (a ++ b),
    ← carry_read missing c (a ++ b)]
  exact (indistinguishable missing c (a ++ b)).mpr (.inr ⟨by decide, by decide⟩)

end Segment
