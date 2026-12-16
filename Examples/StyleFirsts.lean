import Applications.Incremental.LocalFirst
import Examples.StyleHints

/-! Compare local first hits with support search and a single root hint. -/
namespace StyleRepair.TextEdit.Names.Relative.Firsts
open Incremental.Postings Window Window.Direct Support Incremental.Ordered
abbrev Slot := LocalFirst.Index Line Key
abbrev Change := LocalFirst.Edit Line Key

def pre (env : Scope) : Key → Bool := enabled env none

private theorem two_filters (e₁ e₂ : Scope) (xs : List Line) (k n : Nat) :
    let t := Segment.prepare (LocalFirst.weight format (pre e₁)) xs
    LocalFirst.query (pre e₂) k n t =
      scan k (fun a => pre e₁ a && pre e₂ a) format n xs :=
  LocalFirst.query_eq (fun _ => rfl) (Segment.prepare_spec _ _).1 k n

private theorem history (env : Scope) (ls : List Line) (es : List Change) (k n : Nat) :
    let x := (ls,pre env)
    let old := es.foldl LocalFirst.change x
    let s := fun b => es.foldl (LocalFirst.update format b) (LocalFirst.build format b x)
    let r := fun b => LocalFirst.query (LocalFirst.test b (s b).2) k n (s b).1
    (r false,r true) = (scan k old.2 format n old.1,scan k old.2 format n old.1) :=
  congrArg₂ Prod.mk (LocalFirst.history format false _ es k n)
    (LocalFirst.history format true _ es k n)

private theorem retained :
    let xs := ['z','z','a'].map useName
    let s := LocalFirst.build format true (xs,pre [])
    let t := LocalFirst.update format true s (.bind (pre [('z',false)]))
    let u := LocalFirst.update format true t (.set 0 (useName 'b'))
    let w := LocalFirst.update format true u (.append [useName 'b'])
    let get := LocalFirst.query (fun _ => true) (A := Line) (K := Key)
    get 0 2 s.1 = some (2,some 'z') ∧
    get 0 2 t.1 = some (10,some 'a') ∧
    get 0 9 w.1 = some (9,some 'b') ∧
    get 18 9 w.1 = some (21,some 'b') ∧
    get 6 2 s.1 = some (6,some 'z') := by decide +kernel

abbrev Prepared := Overlay.Built Key
def paint (xs : List Line) :=
  Overlay.paint increasing format (Incremental.Cursor.Weight.build Overlay.unitRows xs)

def put (i : Nat) (x : Line) : Shared → Prepared
  | .empty => Overlay.wrap .empty
  | .leaf w e => if i = 0 then ⟨Support.leaf format x,{leaves := 1}⟩ else Overlay.wrap (.leaf w e)
  | .branch s l r =>
    if i < (info l).count then
      Overlay.node increasing s.count (put i x l) (Overlay.wrap r)
    else
      Overlay.node increasing s.count (Overlay.wrap l) (put (i-(info l).count) x r)

/-- Endpoint and cursor comparisons and additions of byte offsets.
No hint lookup can hide the cost of reaching a right subtree. -/
def positions (v : Key → Bool) (k n : Nat) : Shared → Nat
  | .empty => 0
  | .leaf .. => 1
  | .branch s l r =>
    if n+s.width ≤ k then 2
    else if k ≤ n && !(s.keys.any v) then 3
    else 3 + positions v k n l + if (seek v k n l).isSome then 0
      else 1 + positions v k (n+(info l).width) r

def jumps (f : Key → Bool) (k n : Nat) : Slot → Nat
  | .empty => 0
  | .leaf .. => 1
  | .node _ p l r =>
    if n+p.width ≤ k then 2 else
    match p.event with
    | none => 2
    | some (j,x) =>
      if k ≤ n+j && f x then 4 else
        4 + jumps f k n l + if (LocalFirst.query f k n l).isSome then 0
          else 1+jumps f k (n+l.effect.width) r

def paths (env : Scope) (live : Bool) (k n : Nat) : Slot → Hints.Work
  | .empty => {nodes := 1}
  | .leaf _ p =>
    if n < k || live then {nodes := 1}
    else {Hints.probes env none (p.event.map Prod.snd).toList with nodes := 1}
  | .node _ p l r =>
    if n+p.width ≤ k then {nodes := 1} else
    match p.event with
    | none => {nodes := 1}
    | some (j,a) =>
      let early := decide (k ≤ n+j)
      let work := if early && !live then Hints.probes env none [a] else {}
      let z := {work with nodes := 1}
      if early && (live || pre env a) then z else
      let left := z.plus (paths env live k n l)
      if (LocalFirst.query (LocalFirst.test live (pre env)) k n l).isSome then left
      else left.plus (paths env live k (n+l.effect.width) r)

def bill (a : Hints.Work) := a.nodes+a.tests+a.bindings+a.misses
def queryCosts (env : Scope) (k n : Nat) (t : Shared) (p : Option (Nat × Key)) (a b : Slot) :
    Except String (List Nat) := do
  let v := pre env
  let q := seek v k n t
  unless q == shortcut v k p (fun _ => seek v k n t) &&
      q == LocalFirst.query v k n a && q == LocalFirst.query (fun _ => true) k n b do
    throw "wrong raw key"
  let w := Hints.observe env none false k n none t
  let ordinary := bill w + positions v k n t
  let cached := match p with
    | none => 1
    | some (j,x) =>
      if j < k then 2+ordinary
      else 2+bill (Hints.probes env none [x]) + if v x then 0 else ordinary
  let r := paths env false k n a
  let f := paths env true k n b
  return [ordinary,cached,bill r+jumps v k n a,bill f+jumps (fun _ => true) k n b,
    w.nodes,w.tests,w.bindings,r.nodes,r.tests,r.bindings,f.nodes]

inductive Move
  | assign (i : Nat) (x : Line)
  | add (xs : List Line)
  | env (e : Scope)
  | origin (n : Nat)
  | ask (k : Nat) (count : Nat)

def bindWork (env : Scope) (xs : List Line) :=
  ((xs.filterMap format.key).map (fun x => bill (Hints.probes env none [x]))).sum

def metrics : Shared → Nat × Nat × Nat
  | .empty => (0,0,0)
  | .leaf .. => (1,0,0)
  | .branch s l r =>
    let (a,b,c) := metrics l
    let (d,e,f) := metrics r
    (a+d,b+e+1,c+f+s.keys.length)

def loadRoot (n : Nat) (t : Shared) :=
  let x := Hints.prep t
  (Support.initial n t,x.1+1+positions (fun _ => true) 0 n t)

def trial (env : Scope) (rows : List Line) (ms : List Move) : Except String (List Nat) := do
  let mut n := 2
  let mut xs := rows
  let mut e := env
  let mut raw := LocalFirst.build format false (xs,pre e)
  let mut fixed := LocalFirst.build format true (xs,pre e)
  let mut t := paint xs
  let mut cached := loadRoot n t.tree
  let mut edits := t.work.leaves+t.work.branches
  let mut joins := t.work.branches
  let mut comparisons := t.work.comparisons
  let mut charge := cached.2
  let mut rebinds := 0
  let mut binding := bindWork e xs
  let mut questions := 0
  let mut work := List.replicate 11 0
  for m in ms do
    match m with
    | .ask k cnt =>
      let ref := scan k (pre e) format n xs
      unless ref == seek (pre e) k n t.tree do throw "support"
      let a ← queryCosts e k n t.tree cached.1 raw.1 fixed.1
      work := List.zipWith (fun i j => i+cnt*j) work a
      questions := questions+cnt
    | .origin p =>
      n := p
      cached := loadRoot n t.tree
      charge := charge+cached.2
    | .env new =>
      e := new
      let q : Change := LocalFirst.Edit.bind (pre e)
      raw := LocalFirst.update format false raw q
      fixed := LocalFirst.update format true fixed q
      let (a,b,_) := metrics t.tree
      rebinds := rebinds+2*a+5*b
      binding := binding+bindWork e xs
    | _ =>
      let (z,ys,q,extra) : Prepared × List Line × Change × List Line := match m with
        | .assign i x => (put i x t.tree,xs.set i x,LocalFirst.Edit.set i x,if i < xs.length then [x] else [])
        | .add ys =>
          let u := paint ys
          let w := Overlay.node increasing (xs.length+ys.length) (Overlay.wrap t.tree) u
          (w,xs++ys,LocalFirst.Edit.append ys,ys)
        | _ => (t,xs,LocalFirst.Edit.append [],[])
      t := z
      xs := ys
      raw := LocalFirst.update format false raw q
      fixed := LocalFirst.update format true fixed q
      binding := binding+bindWork e extra
      edits := edits+t.work.leaves+t.work.branches
      joins := joins+t.work.branches
      comparisons := comparisons+t.work.comparisons
      cached := loadRoot n t.tree
      charge := charge+cached.2
  let (_,b,c) := metrics t.tree
  return [questions,b,c,edits,joins,comparisons,charge,rebinds,binding] ++ work

def reports : Except String (List (List Nat)) := do
  let z := useName 'z'
  let a := useName 'a'
  let xs := List.replicate 63 z ++ [a]
  let e : Scope := [('z',false)]
  let allOff : Scope := [('z',true),('a',false)]
  let moves : List Move :=
    [.ask 130 8,.assign 32 (useName 'α'),.ask 130 8,.origin 11,.ask 140 8,
     .add [z,a],.ask 268 8,.env e,.ask 139 8,.env [],.ask 3 8]
  return [← trial [] [] [.ask 0 1],← trial [] (List.replicate 4 ⟨.blue,[]⟩) [.ask 3 8],
    ← trial [] xs [.ask 2 1],← trial [] xs [.ask 130 1],← trial [] xs [.ask 130 32],
    ← trial e xs [.ask 2 1],← trial e xs [.ask 2 32],
    ← trial allOff xs [.ask 40 32],
    ← trial [] xs moves,← trial [] xs (List.replicate 8 [.env e,.ask 2 1,.env [],.ask 2 1]).flatten,
    ← trial [] [] [.assign 0 a,.ask 0 1]]

def display : IO Unit := do
  match reports with
  | .error msg => throw (IO.userError msg)
  | .ok rows => for row in rows do IO.println s!"{row}"

end StyleRepair.TextEdit.Names.Relative.Firsts
