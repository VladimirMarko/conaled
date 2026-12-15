import Reply
import PostcardChecks

namespace PostcardReference
open SingleDraw SingleDraw.Postcard

theorem ordinary (r : Request) : entry_postcard.execute r = reply r := by
  refine entry_eq entry_postcard (evaluate lang direct postcard)
    (fun s => entry_postcard.correct s) ?_ r
  intro x y t
  match t with
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ => rfl

end PostcardReference
