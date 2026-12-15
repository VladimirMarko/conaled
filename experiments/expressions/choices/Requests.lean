import Path

namespace Requests
open AuthorSource Auxiliary Lean

def under (n : Nat) : List Side := List.replicate n .body
def head (n : Nat) : List Side := List.replicate n .fn
def chain : E := .const `SquareKit.Author.chain []
def cross : E := .const `AuthorText.user_cross []

def witness (binders index : Nat) (leg : List Side) : List Demand :=
  let call := under binders ++ leg
  [⟨under binders ++ head 6, chain, []⟩,
   ⟨call ++ head 6, cross, []⟩,
   ⟨call ++ [.arg], .app (.bvar index) (.bvar 0), [(index,"cb"),(0,"t")]⟩]

def first := witness 13 4 [.fn, .arg]
def moved := witness 13 1 [.fn, .arg]
def shifted := witness 14 5 [.fn, .arg]
def copied := witness 13 4 [.arg, .arg, .fn, .arg]

def endpoints : List Demand :=
  let call := under 10 ++ head 2 ++ [.arg] ++ under 2
  let v : E := .bvar 6
  let w : E := .bvar 5
  let l : E := .bvar 1
  let m : E := .bvar 0
  let fork : E := .app (.app (.app (.const `SquareKit.Author.forkOf []) (.bvar 11)) l) m
  [⟨under 10 ++ head 8, .const `AuthorText.user_treeUnique [], []⟩,
   ⟨call ++ head 6, chain, []⟩,
   ⟨call ++ head 4 ++ [.arg], .app v (.app w fork), [(11,"X"),(6,"v"),(5,"w"),(1,"l"),(0,"m")]⟩,
   ⟨call ++ head 2 ++ [.arg], .app (.app (.bvar 7) (.app v (.app w l))) (.app v (.app w m)), [(7,"g")]⟩]

/-- The argument at the first crossing is cb applied to t. The labels belong
to the expanded source context, and the indices to the installed projection. -/
theorem first_argument {approved base env draft full}
    (ok : checkSelection approved base env draft full `AuthorText.user_across first = true) :
    let path := under 13 ++ [.fn, .arg, .arg]
    (∃ x ty t xs u, Entry.declare x true ty (some t) ∈ full ∧
      (Entry.declare x true ty (some t)).key.2 = `AuthorText.user_across ∧
      localTerm path [] t = some (xs,u) ∧ xs[4]? = some "cb" ∧ xs[0]? = some "t") ∧
    (select env `AuthorText.user_across).bind (focus path) =
      some (.app (.bvar 4) (.bvar 0)) := by
  let d : Demand := ⟨under 13 ++ [.fn, .arg, .arg],
    .app (.bvar 4) (.bvar 0), [(4,"cb"),(0,"t")]⟩
  have mem : d ∈ first := .tail _ (.tail _ (.head _))
  obtain ⟨⟨x,ty,t,xs,u,he,hn,ht,h⟩,eq⟩ := (selection_sound ok).2.2.2 d mem
  exact ⟨⟨x,ty,t,xs,u,he,hn,ht,h (4,"cb") (.head _),h (0,"t") (.tail _ (.head _))⟩,eq⟩

end Requests
