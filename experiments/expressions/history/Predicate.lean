import Across

namespace AuthorSource.History.Predicate
open Term Auxiliary

def left : Route := [.fn,.arg]
def claims : Group :=
  [(Requests.head 4,.fixed `SquareKit.Author.pair []),
   (Requests.head 3 ++ [.arg],.app (.slot "P") (.slot "y")),
   (left ++ Requests.head 6,.fixed `SquareKit.Author.along []),
   (left ++ [.fn,.arg],.slot "e"),(left ++ [.arg],.slot "u")]

def commands (key : String) (p : Place) : Option (List Edit) := do
  let .app (.app h (.app f _)) (.app a _) := p.group | none
  let change := Edit.change [.arg] (app a (.ref "v"))
  let some u := p.params[5]? | none
  let some v := p.params[6]? | none
  let ordered := (p.params.set 5 v).set 6 u
  let swap := Edit.extend ordered
  let tag := p.result
  let big := Across.op "Both" [tag,tag]
  let pair := Across.op "pair" [tag,tag]
  let add := Edit.extend (ordered ++ [("collapse", .all "z" big tag)])
  let outer := [Frame.right (.ref "collapse")]
  let duplicate := fun out side => Edit.duplicate out [.right pair] [] (some side)
  match key with
  | "rightOnly" => return [change]
  | "swapUV" => return [change,swap]
  | "larger" => return [change,swap,duplicate [] true]
  | "keepRight" => return [change,swap,add,duplicate outer true]
  | "keepLeft" => return [change,swap,add,duplicate outer false]
  | "newRight" =>
    let changed := app (app h (app f (.ref "v"))) (app a (.ref "v"))
    return [change,swap,add,.wrap (outer ++ [.left changed,.right pair])]
  | "lost" => return [change,swap,.extend (ordered ++ [("t",app (.ref "P") (.ref "y"))]),
      .change left (.ref "t")]
  | _ => none

end AuthorSource.History.Predicate
