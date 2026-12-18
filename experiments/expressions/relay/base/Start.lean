import AuthorFile_Route
import Route
import Archive
import Journal

namespace Start
open Shelf Segment

theorem route (s x y : Word) (F G : Word → Word) (f g : Part s → Part s)
    (hf : Related s F f) (hg : Related s G g) :
    Projects.P_Route.user_link s f g (mark s x) (mark s y) =
      mark s (x ++ (F x ++ G y)) := by
  apply frame_mark
  change alpha s (f (mark s x)) (g (mark s y)) = _
  rw [hf x, hg y, alpha_mark]

theorem same (s : Word) (f g : Part s → Part s) (a b : Part s) :
    Direct.link s f g a b = Projects.P_Route.user_link s f g a b := rfl

end Start
