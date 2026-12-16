import SquareKit.DependentTheoryMaps.SelectionPlan
import Applications.Containers.ScopedFork

/-! Repeated ranks with merged names, hidden locals and different forks. -/
namespace Examples.PairEdit
open SquareKit.DependentTheoryMaps Site Positions
set_option autoImplicit false
set_option warningAsError true

def sc : Signature := ⟨Unit, fun _ => 2, fun _ _ => 1⟩
abbrev Tree (V : Type) := Expr sc V

variable {V : Type}

def pair (l r : Tree (Fin 1 ⊕ V)) : Tree V :=
  .app () fun i => if i.val = 0 then l else r

def leaf (x : V) : Tree (Fin 1 ⊕ V) := .var (.inr x)
def closed (V : Type) : Tree (Fin 1 ⊕ V) := .var (.inl 0)

def late : Nat → {V : Type} → V → Tree V
  | 0, _, x => pair (leaf x) (leaf x)
  | n+1, V, x => pair (closed V) (late n (.inr x))

def full : Nat → {V : Type} → V → Tree V
  | 0, _, x => .var x
  | n+1, _, x => pair (full n (.inr x)) (full n (.inr x))

def wide (n : Nat) : Tree Nat := pair (full n (.inl 0)) (late 0 (.inr 0))

def labels : Labels sc Nat := fun _ _ => 7

def view (t : Tree Nat) := uses labels 7 t

def edit (t : Tree Nat) (i j : Nat) (v w : Nat) :=
  (((Site.prepare t).revise i j v w).map fun s => view s.term)

private theorem hidden : view (wide 3) = [(0,7),(0,7)] := rfl

private def firstSite : Site sc (late 1 (0 : Nat)) 0 :=
  .child (1 : Fin 2) (.child (0 : Fin 2) (.here _))

private def secondSite : Site sc (late 1 (0 : Nat)) 0 :=
  .child (1 : Fin 2) (.child (1 : Fin 2) (.here _))

private theorem separate : firstSite.path ≠ secondSite.path :=
  show ([1, 0] : List Nat) ≠ [1, 1] by decide

private theorem order_independent :
    ∃ r : Site sc (firstSite.edit 1) 0, ∃ s : Site sc (secondSite.edit 2) 0,
      r.path = [1, 1] ∧ s.path = [1, 0] ∧ r.edit 2 = s.edit 1 ∧
      view (r.edit 2) = [(1, 7), (2, 7)] := by
  obtain ⟨r, s, hr, hs, h, e⟩ := Site.commute firstSite secondSite separate 1 2
  refine ⟨r, s, hr, hs, e, ?_⟩
  rw [← h]
  rfl

private theorem saved_layers :
    ∃ f : Applications.Containers.Path.Fork (Site.shape sc) Unit,
      f.first = firstSite.trace ∧ f.second = secondSite.trace ∧ f.stem.length + 1 = 2 := by
  obtain ⟨f, h, g, _, e⟩ := Site.savings firstSite secondSite separate
  change 2 + (f.stem.length + 1) = 2 + 2 at e
  exact ⟨f, h, g, Nat.add_left_cancel e⟩

private theorem planned :
    ∃ z : Site sc (firstSite.edit 1) 0,
      ((Site.prepare (late 1 0)).revise 0 1 1 2).map Site.Indexed.term = some (z.edit 2) ∧
      Site.Ready (Site.prepare (late 1 0)).plan (z.edit 2) := by
  obtain ⟨z, _, p, _, h⟩ := (Site.prepare (late 1 0)).valid.apply_eq labels 7
    firstSite secondSite (i := 0) (j := 1) rfl rfl (by decide) 1 2
  rw [Site.Indexed.result]
  exact ⟨z, p, h⟩

private theorem beyond :
    (Site.prepare (wide 2)).revise 1 2 1 2 = none := by
  rw [Site.Indexed.rejected _ labels 7]
  exact Or.inr (Or.inr (Nat.le_refl 2))

def sealedTree (X : Type) : Tree X := pair (closed X) (closed X)

private theorem sealed_empty (X : Type) : walk (fun _ => true) (sealedTree X) = [] := rfl

def tunnel : Nat → {V : Type} → V → Tree V
  | 0, _, x => pair (leaf x) (leaf x)
  | n+1, V, x => pair (sealedTree (Fin 1 ⊕ V)) (tunnel n (.inr x))

private theorem adjacent :
    edit (late 3 0) 0 1 1 2 = some [(1,7),(2,7)] := rfl

private theorem reversed_pair :
    edit (late 3 0) 1 0 1 2 = some [(2,7),(1,7)] := rfl

private theorem merged :
    edit (full 2 0) 0 3 1 1 = some [(1,7),(0,7),(0,7),(1,7)] := rfl

private theorem invalid : edit (wide 2) 1 2 1 2 = none := rfl
private theorem identical : edit (wide 2) 1 1 1 1 = none := rfl

private theorem again :
    (((Site.prepare (wide 2)).revise 0 1 1 1).bind fun s =>
      (s.revise 1 0 2 3).map fun t => view t.term) = some [(3,7),(2,7)] := rfl

end Examples.PairEdit

namespace Examples.PairEdit
open SquareKit.DependentTheoryMaps Site Positions
set_option autoImplicit false
set_option warningAsError true

def nodes : {V : Type} → Tree V → Nat
  | _, .var _ => 1
  | _, .app _ xs => 1 + nodes (xs (0 : Fin 2)) + nodes (xs (1 : Fin 2))

def diverge : List Nat → List Nat → List Nat × List Nat × List Nat
  | i :: xs, j :: ys =>
    if i = j then
      let (s,l,r) := diverge xs ys
      (i :: s,l,r)
    else ([],i :: xs,j :: ys)
  | l,r => ([],l,r)

def repeated (i j : Nat) : Nat → Site.Indexed sc Nat → List (Nat × Nat) → Bool
  | 0, _, _ => true
  | a+1, state, expected =>
    match state.revise i j a (a+1) with
    | none => false
    | some updated =>
      let next := (expected.set i (a,7)).set j (a+1,7)
      view updated.term == next && repeated i j a updated next

def exercise (t : Tree Nat) (i j : Nat) : IO Unit := do
  let state := Site.prepare t
  let g := state.plan
  let ps := walk (fun _ => true) t
  let a := g.single i
  let b := g.single j
  let c := g.joint i j
  let some (x,y) := c.result | throw <| IO.userError "missing"
  unless a.result == some x && b.result == some y &&
      ps[i]? == some x && ps[j]? == some y do throw <| IO.userError "selection"
  let direct := fun k => (Site.lookup labels 7 t k).map fun p => p.2.path
  unless direct i == some x && direct j == some y do throw <| IO.userError "reference"
  let some s := state.revise i j 3 4 | throw <| IO.userError "edit"
  let some u := s.revise j i 5 5 | throw <| IO.userError "repeat"
  unless view s.term == ((view t).set i (3,7)).set j (4,7) &&
      view u.term == ((view t).set i (5,7)).set j (5,7) do
    throw <| IO.userError "observation"
  unless repeated i j 8 state (view t) do throw <| IO.userError "history"
  let (stem,l,r) := diverge x y
  IO.println s!"{nodes t} {ps.length} {g.cells} {ps.map List.length |>.sum} {a.blocks+b.blocks} {c.blocks} {x.length+y.length} {copies x y} {stem.length} {l.length} {r.length}"

#eval exercise (late 64 0) 0 1
#eval exercise (tunnel 64 0) 0 1
#eval exercise (pair (late 63 (.inr 0)) (late 63 (.inr 0))) 0 3
#eval exercise (full 10 0) 0 1
#eval exercise (full 10 0) 0 1023
#eval exercise (wide 10) 0 1
#eval diverge [1,1,0,1] [1,1,1,0,1]

end Examples.PairEdit
