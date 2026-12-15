import Family
open ScopedFamily
namespace IterationCost
def repeated : Nat → Recipe
  | 0 => .pair .seed .seed
  | n+1 => .body (repeated n)

end IterationCost
