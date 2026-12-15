import Query
namespace Ordered
open ScopedFamily

def repeatedBody : Nat → ScopedFamily.Tree 1
  | 0 => .cat .here .here
  | i+1 => .cat .here (.outer (.bind (.input false) (repeatedBody i)))

/-- The two independent installations must match this same scoped tree. -/
private theorem chosen_eq : chosen = .bind (.input false) (repeatedBody 6) := rfl

#eval (view (fun _ => (1 : Nat)) [false] [true]).info.width
