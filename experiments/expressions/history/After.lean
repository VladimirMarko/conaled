import Boundary
import Predicate

namespace AuthorSource.History.Predicate
open Term Auxiliary

/-- Revisit the setter's result change and a mutation outside the selected copy. -/
def after (key : String) (p : Place) : Option RevisionEdit := do
  let tag := p.result
  let .app (.app h (.app f _)) (.app a _) := p.group | none
  let changed := app (app h (app f (.ref "v"))) (app a (.ref "v"))
  let pair := Across.op "pair" [tag,tag]
  match key with
  | "retarget" => return ⟨← commands "larger" p, some (Across.op "Both" [tag,tag]),none⟩
  | "outside" => return ⟨← commands "keepLeft" p,none,some (1,changed)⟩
  | "inside" =>
    let left := app f (.ref "u")
    return ⟨← commands "keepRight" p,none,some (1,app pair (app (app h left) (app a (.ref "v"))))⟩
  | _ => none

end AuthorSource.History.Predicate
