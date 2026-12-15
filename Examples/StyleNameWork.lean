import Examples.StyleNameEdit

/-! Logical work for three query paths and a posting update. The
observer itself may traverse lists repeatedly. -/
namespace StyleRepair.TextEdit.Names
open Incremental.Postings

def tests {A : Type} (p : A → Bool) : List A → Nat
  | [] => 0
  | x :: xs => if p x then 1 else 1 + tests p xs

def nameTests (env : Scope) : Key → Nat
  | none => 0
  | some c => tests (fun p => c == p.1) env

def lineCost (env : Scope) (l : Line) :=
  ((format.key l).map (nameTests env)).getD 0

def scanCost (env : Scope) (h : Linked.Binding) (k : Nat) (n : Nat) : List Line → Nat × Nat
  | [] => (0,0)
  | x :: xs =>
    if ((format.key x).filter (enabled env h)).isSome && decide (k ≤ n) then
      (1,lineCost env x)
    else
      let u := scanCost env h k (n + format.width x) xs
      (1+u.1,lineCost env x + u.2)

def summaryCost (env : Scope) (h : Linked.Binding) (k : Nat) :
    List (Key × Nat) → Nat × Nat
  | [] => (0,0)
  | x :: xs =>
    if enabled env h x.1 && decide (k < x.2) then (1,nameTests env x.1)
    else
      let u := summaryCost env h k xs
      (1+u.1,nameTests env x.1 + u.2)

def bucketCost (env : Scope) (h : Linked.Binding) (k : Nat) (b : Bucket Key) :=
  if enabled env h b.key then tests (k ≤ ·) b.hits else 0

def traffic (s : State) (k : Nat) :=
  let h := s.doc.source.scope
  let direct := scanCost s.env h k 2 s.doc.source.rows
  let index := summary s.table
  let z := summaryCost s.env h k index
  let fallback := if possible k (enabled s.env h) index then direct else (0,0)
  let names := (s.table.map fun b => nameTests s.env b.key).sum
  let visits := (s.table.map (bucketCost s.env h k)).sum
  (direct,(z,fallback),(s.table.length,names,visits))

/-- The duplicate check searches previously seen keys newest first. -/
def distinctCost (acc : List Key) : List Key → Nat
  | [] => 0
  | x :: xs =>
    tests (x == ·) acc + distinctCost (if x ∈ acc then acc else x :: acc) xs

def setup (ls : List Line) :=
  let keys := ls.filterMap format.key
  let d := keys.eraseDups.length
  (ls.length,keys.length,d,distinctCost [] keys,d * ls.length)

def changes (s : State) (ys : List Line) :=
  let a := strip s.doc.source.rows ys
  let b := strip a.old.reverse a.fresh.reverse
  let hi := 2 + format.size a.prefixRows + format.size b.old.reverse
  let keys := s.table.map Bucket.key ++ b.fresh.reverse.filterMap format.key
  let prev := s.table.flatMap Bucket.hits
  let search := (keys.eraseDups.map fun k => tests (fun x => x.key == k) s.table).sum
  (a.prefixRows.length,b.old.length,b.fresh.length,b.prefixRows.length,
    distinctCost [] keys,search,keys.eraseDups.length * b.fresh.length,
    2 * prev.length,(prev.filter (hi ≤ ·)).length)

def checked (s : State) (k : Nat) : Bool :=
  let d := s.doc.source
  let ref := Incremental.Cursor.first k (report s.env d.scope 2 d.rows)
  guarded s k == ref && next s k == ref && render (scan k (enabled s.env d.scope) format 2 d.rows) == ref

end StyleRepair.TextEdit.Names
