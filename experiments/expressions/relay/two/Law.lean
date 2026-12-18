import AuthorFile_Route
import Route
import Frames

set_option autoImplicit false
set_option warningAsError true

namespace Second
open Shelf Segment Projects.P_Route

theorem same (s : Word) (f g : Part s → Part s) (a b : Part s) :
    Direct.link s f g a b = user_link s f g a b := rfl

theorem route (s x y : Word) (F G : Word → Word) (f g : Part s → Part s)
    (hf : Related s F f) (hg : Related s G g) :
    user_link s f g (mark s x) (mark s y) =
      mark s ((x ++ y) ++ ((x ++ y) ++ G (F (x ++ y)))) := by
  apply frame_of_eq s (x ++ y) _ _ _ (alpha_mark s y x)
  change suffix s (g (f _)) _ = _
  rw [hf _, hg _]
  exact beta_mark _ _ _

end Second
