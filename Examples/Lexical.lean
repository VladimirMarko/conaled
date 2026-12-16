import Applications.Incremental.Lookup

/-! A lexical search policy on top of two explicitly selected catalogs. -/
set_option autoImplicit false
set_option warningAsError true

namespace Examples.Lexical
open Incremental.Lookup

inductive Place where
  | localName
  | provider (group : String)
  deriving Repr, DecidableEq

inductive Cell where
  | order
  | entry (p : Place) (name : String)
  deriving Repr, DecidableEq

inductive Value where
  | absent
  | order (groups : List String)
  | direct (moduleName decl : String) (line : Nat)
  | alias (next : String)
  deriving Repr, DecidableEq

inductive Result where
  | found (owner : Place) (moduleName decl : String) (line : Nat)
  | missing (name : String)
  | cycle (name : String)
  | limit (name : String)
  | invalid (cell : Cell)
  deriving Repr, DecidableEq

abbrev Ask := Query Cell Value
abbrev Table := Cell → Value

def use (p : Place) (s : String) (again : String → Ask Result) : Value → Ask Result
  | .absent => .done (.missing s)
  | .order _ => .done (.invalid (.entry p s))
  | .direct m c n => .done (.found p m c n)
  | .alias k => again k

def imports (s : String) (again : String → Ask Result) : List String → Ask Result
  | [] => .done (.missing s)
  | g::gs =>
    let p := Place.provider g
    (Query.read (.entry p s)).bind fun v =>
      if v = .absent then imports s again gs else use p s again v

def seek (s : String) (again : String → Ask Result) : Ask Result :=
  (Query.read (.entry .localName s)).bind fun v =>
    if v = .absent then
      (Query.read .order).bind fun
        | .order gs => imports s again gs
        | _ => .done (.invalid .order)
    else use .localName s again v

def resolve : Nat → List String → String → Ask Result
  | 0,_,s => .done (.limit s)
  | n+1,path,s =>
    if s ∈ path then .done (.cycle s)
    else seek s (resolve n (s::path))

def explicit (g s : String) : Ask Result :=
  (Query.read (.entry (.provider g) s)).bind
    (use (.provider g) s (fun _ => .done (.invalid (.entry (.provider g) s))))

def find (t : Table) (s : String) (again : String → Result) (gs : List String) : Result :=
  match gs.findSome? (fun g =>
    let p := Place.provider g
    match t (.entry p s) with
    | .absent => none
    | .alias k => some (again k)
    | .direct m c n => some (.found p m c n : Result)
    | .order _ => some (.invalid (.entry p s))) with
  | none => .missing s
  | some a => a

def fresh (t : Table) : Nat → List String → String → Result
  | 0,_,s => .limit s
  | n+1,path,s =>
    if s ∈ path then .cycle s else
    let next := fresh t n (s::path)
    match t (.entry .localName s) with
    | .alias k => next k
    | .direct m c i => .found .localName m c i
    | .order _ => .invalid (.entry .localName s)
    | .absent =>
      match t .order with
      | .order gs => find t s next gs
      | _ => .invalid .order

theorem imports_eq (t : Table) (s : String) (again : String → Ask Result)
    (other : String → Result) (same : ∀ k, ((again k).run t).1 = other k) (gs : List String) :
    ((imports s again gs).run t).1 = find t s other gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    rw [imports,find,List.findSome?_cons]
    cases h : t (.entry (.provider g) s) <;>
      simp only [Query.bind,Query.read,h,ite_true,reduceCtorEq,ite_false,use,Query.done,same]
    exact ih

theorem resolve_eq (t : Table) (fuel : Nat) (path : List String) (s : String) :
    ((resolve fuel path s).run t).1 = fresh t fuel path s := by
  induction fuel generalizing path s with
  | zero => rfl
  | succ n ih =>
    rw [resolve,fresh]
    split
    · rfl
    cases h : t (.entry .localName s) <;>
      simp only [seek,Query.bind,Query.read,h,ite_true,reduceCtorEq,ite_false,use,Query.done,ih]
    cases v : t .order <;> try rfl
    exact imports_eq _ _ _ _ (ih _) _

def initial (slot : Cell → Nat) (n : Nat) (t : Table) (uses : List String) :=
  (t, Incremental.Ordered.Segment.prepare (weigh slot (resolve n []) t) uses)

theorem all_uses (slot : Cell → Nat) (n : Nat) (t : Table) (uses : List String)
    (ds : List (Cell × Value)) :
    let z := ds.foldl (revise slot (resolve n [])) (initial slot n t uses)
    let now := ds.foldl change t
    (collect z.2 []).map Prod.fst = uses.map (fresh now n []) := by
  have h := history slot (resolve n []) (s := initial slot n t uses)
    (Incremental.Ordered.Segment.prepare_spec _ uses).1 ds
  dsimp only
  rw [h.2,List.map_map]
  exact List.map_congr_left fun s _ => resolve_eq _ _ _ _

private def counter : Table
  | .order => .order ["Counter","Tape"]
  | .entry .localName "a" => .alias "zero"
  | .entry (.provider "Counter") "zero" => .direct "Init" "Nat.zero" 2
  | .entry (.provider "Counter") "yes" => .direct "Init" "Bool.true" 8
  | .entry (.provider "Tape") "yes" => .direct "Init" "Option.some" 3
  | _ => .absent

private def swapOrder : Cell × Value := (.order,.order ["Tape","Counter"])
private def insertZero : Cell × Value :=
  (.entry (.provider "Tape") "zero",.direct "Init" "Bool.false" 25)

private def bit : Cell → Nat
  | .entry (.provider "Tape") "zero" => 1
  | _ => 0

private theorem stale :
    let q := resolve 4 []
    let x := initial bit 4 counter ["a"]
    let y := revise bit q x swapOrder
    let z := revise bit q y insertZero
    let wrong := revise bit q (y.1,x.2) insertZero
    let read := fun t => (collect t []).map Prod.fst
    read x.2 = [.found (.provider "Counter") "Init" "Nat.zero" 2] ∧
      read y.2 = read x.2 ∧ read wrong.2 = read x.2 ∧
      read z.2 = [.found (.provider "Tape") "Init" "Bool.false" 25] ∧
      x.2.effect.2.value = 1 ∧ y.2.effect.2.value = 3 := by
  decide +kernel

private theorem newly_consulted :
    let q := resolve 4 [] "a"
    let t := change counter swapOrder
    q.run t ≠ q.run (change t insertZero) := by
  intro q t h
  have same := (q.record_eq_iff _ _).mp h insertZero.1 (by decide +kernel)
  exact (by decide +kernel : t insertZero.1 ≠ (change t insertZero) insertZero.1) same

private theorem shadow :
    let masked := change counter (.entry .localName "yes",.alias "missing")
    let cycle := change masked (.entry .localName "missing",.alias "yes")
    let get := fun t => ((resolve 4 [] "yes").run t).1
    get counter = .found (.provider "Counter") "Init" "Bool.true" 8 ∧
    get (change counter swapOrder) = .found (.provider "Tape") "Init" "Option.some" 3 ∧
    get masked = .missing "missing" ∧ get cycle = .cycle "yes" ∧
    get (change cycle swapOrder) = .cycle "yes" := by
  decide +kernel

private theorem fuel_boundary :
    let loop := change counter (.entry .localName "zero", .alias "a")
    let get := fun n => ((resolve n [] "a").run loop).1
    get 2 = .limit "a" ∧ get 3 = .cycle "a" := by
  decide +kernel

private theorem repeated (ds : List (Cell × Value)) :
    let z := ds.foldl (revise bit (resolve 4 [])) (initial bit 4 counter ["a","yes","a"])
    (collect z.2 []).map Prod.fst = ["a","yes","a"].map (fresh (ds.foldl change counter) 4 []) :=
  all_uses bit 4 counter _ ds

open Applications.Selection.CoordinateQueries in
private def firstRead : Query (Fin 2) String String :=
  Query.ofRuns (fun | [] => .inr 0 | (_,v)::_ => .inl v)
    (fun x => (x 0,[(0,x 0)])) (fun _ => .query rfl (.done rfl))

private theorem second_ignored (x y : Fin 2 → String) (h : x 0 = y 0) :
    firstRead.run x = firstRead.run y := by
  apply firstRead.replay
  simp [firstRead,Query.ofRuns,h]

end Examples.Lexical
