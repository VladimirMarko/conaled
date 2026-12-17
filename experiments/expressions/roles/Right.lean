import Intent

namespace Segment

theorem correct : Correct := fun _ _ _ _ => rfl

theorem reads (s a b c : Word) :
    Projects.P_Client.user_link s (read s a) (read s b) (read s c) =
      read s (c ++ (a ++ b)) :=
  interpretation correct s a b c

end Segment
