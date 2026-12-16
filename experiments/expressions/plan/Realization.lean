import UseTable
import LawClient

namespace NamedRows
open ScopedFamily Lean

def lookup (rs : List Row) (id : Name) (n : Nat) : Option (Node n) := do
  let r ← rs.find? (·.name == id)
  if h : r.depth = n then some (h ▸ r.expr) else none

/-- A finite derivation follows uses at the required depth. Each use can
cite a named predecessor proof, including two uses of the same row. -/
inductive Realizes (rs : List Row) : {n : Nat} → Node n → Tree n → Prop
  | use {id : Name} {x : Node n} {t : Tree n} :
      lookup rs id n = some x → Realizes rs x t → Realizes rs (.use id) t
  | input (b : Bool) : Realizes rs (.input b) (.input b)
  | here : Realizes rs (.here (n := n)) .here
  | outer {x : Node n} {t} : Realizes rs x t → Realizes rs (.outer x) (.outer t)
  | cat {x y : Node n} {t u} :
      Realizes rs x t → Realizes rs y u → Realizes rs (.cat x y) (.cat t u)
  | bind {x : Node n} {y : Node (n+1)} {t u} :
      Realizes rs x t → Realizes rs y u → Realizes rs (.bind x y) (.bind t u)

theorem Realizes.unique {rs : List Row} {x : Node n} {t u : Tree n}
    (h : Realizes rs x t) (k : Realizes rs x u) : t = u := by
  induction h with
  | use e _ ih =>
    cases k with
    | use f g =>
      cases Option.some.inj (e.symm.trans f)
      exact ih g
  | input | here => cases k; rfl
  | outer _ ih => cases k; exact congrArg Tree.outer (ih ‹_›)
  | cat _ _ ih ik => cases k; exact congrArg₂ Tree.cat (ih ‹_›) (ik ‹_›)
  | bind _ _ ih ik => cases k; exact congrArg₂ Tree.bind (ih ‹_›) (ik ‹_›)

open AuthorText SquareKit.Author SuppliedLaw

theorem runs {rs : List Row} (h : Realizes rs (.use root) chosen)
    {t : Tree 0} (k : Realizes rs (.use root) t) (s : Tail) (x y : Word) (z : StackOf s) :
    user_run user_example s x y z =
      ((Plan.mk t (quoteHandler user_active)).value List.append x y, z) := by
  rw [k.unique h]
  exact execution s x y z

end NamedRows
