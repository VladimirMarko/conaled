import Rename
import Requests

namespace AuthorSource.History
open Auxiliary

def peel : Nat → Term → Term → Option (Params × Term × Term)
  | 0, ty, t => some ([],ty,t)
  | n+1, .all x a b, .lam y c d => do
    guard (x = y ∧ a = c)
    let (ps,u,v) ← peel n b d
    return ((x,a)::ps,u,v)
  | _, _, _ => none

def start (count : Nat) (es : List Entry) : Option Place := do
  let some (.declare name true ty (some t)) := es.getLast? | none
  let (ps,u,v) ← peel count ty t
  match v with
  | .lam x a b => return ⟨es.dropLast,name,ps,u,[(x,a)],[],b⟩
  | _ => return ⟨es.dropLast,name,ps,u,[],[],v⟩

namespace Across
open Term

def leg : Route := [.fn,.arg]

def claims : Group :=
  [(Requests.head 6,.fixed `SquareKit.Author.chain []),
   (leg ++ Requests.head 6,.fixed `AuthorText.user_cross []),
   (leg ++ [.arg],.app (.slot "cb") (.slot "t"))]

def fill : Group := claims ++
  [(leg ++ Requests.head 4 ++ [.arg],.app (.slot "a") (.slot "t"))]

def point (x : String) := app (.ref x) (.ref "t")
def op (n : String) (args : List Term) := args.foldl app (.ref n)
def chain (x y z : String) := op "chain" [.ref "A",point x,point y,point z]
def sym (x y : String) := op "symmetry" [.ref "A",point x,point y]

def commands (key : String) (p : Place) : Option (List Edit) := do
  let .app (.app h first) last := p.group | none
  let .app f _ := first | none
  let corrupt := app (app h (app f (point "other"))) last
  let back := app (sym "a" "c") first
  let part := app (chain "c" "a" "e") back
  let surround := Edit.wrap [.right (app h first),.right part]
  let direct := Edit.change [.arg] (app part p.group)
  let reverse := app (sym "a" "e") p.group
  let copy := Edit.duplicate [] [.right (chain "a" "e" "e")]
    [.right (app (chain "e" "a" "e") reverse)]
  let some (_,ty) := p.params[8]? | none
  let insert := fun n => Edit.extend (p.params.take n ++ [("twin",ty)] ++ p.params.drop n)
  let some cb := p.params[8]? | none
  let some other := p.params[11]? | none
  match key with
  | "wrap" => return [surround]
  | "extend" => return [direct]
  | "decoy" => return [.change [.arg] (app part corrupt)]
  | "double" => return [.wrap [.right (sym "e" "a"),.right (sym "a" "e")]]
  | "free" => return [.change [.arg] (app (sym "e" "c") (app (sym "c" "e") last))]
  | "swap" => return [.extend ((p.params.set 8 other).set 11 cb)]
  | "insert" => return [insert 9]
  | "outer" => return [.extend (p.params.take 1 ++ [("fresh",.ref "Small")] ++ p.params.drop 1)]
  | "left" => return [copy (some false)]
  | "right" => return [copy (some true)]
  | "ambiguous" => return [copy none]
  | "erase" => return [.erase]
  | "replace" => return [.change leg first]
  | "identity" => return []
  | "composed" => return [insert 9, surround]
  | _ => none

end Across
end AuthorSource.History
