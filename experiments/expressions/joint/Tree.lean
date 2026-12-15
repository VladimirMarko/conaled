import Frontier
open Lean Frontier AuthorSource
namespace Joint

inductive Index where
  | leaf
  | branch (l : Index) (key : Name) (row : ConstantInfo) (r : Index)

def get : Index → Snapshot
  | .leaf => fun _ => none
  | .branch l k row r => fun n =>
    match Name.cmp n k with
    | .eq => if n = k then some row else none
    | .lt => get l n
    | .gt => get r n

end Joint
