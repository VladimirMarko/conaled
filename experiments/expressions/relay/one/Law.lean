import AuthorFile_Route
import Route

set_option autoImplicit false
set_option warningAsError true

namespace First
open Shelf Segment Projects.P_Route

theorem same (s : Word) (f g : Part s → Part s) (a b : Part s) :
    Direct.link s f g a b = user_link s f g a b := rfl

theorem route (s x y : Word) (F G : Word → Word) (f g : Part s → Part s)
    (hf : Related s F f) (hg : Related s G g) :
    user_link s f g (mark s x) (mark s y) =
      mark s ((y ++ x) ++ (F (G (y ++ x)) ++ (y ++ x))) := by
  apply frame_of_eq s (y ++ x) _ _ _ (beta_mark s x y)
  change alpha s (f (g _)) _ = _
  rw [hg _, hf _, alpha_mark]

end First
