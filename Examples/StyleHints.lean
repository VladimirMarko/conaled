import Applications.Incremental.SupportHint
import Examples.StyleBalanced

/-! Compare raw keys on both merge orders, with a witness or a cached first event. -/
namespace StyleRepair.TextEdit.Names.Relative.Hints
open Incremental.Postings Window Window.Direct Support

private theorem before_render (s : Session) (k : Nat) :
    let t := s.cache.ordered.tree
    let v := enabled s.env s.source.buffer.file.scope
    (descend v k 2 none t, shortcut v k (Support.initial 2 t) (fun _ => seek v k 2 t)) = pair s k := by
  simp only [pair_eq,s.cache.ordered_valid.descend,s.cache.ordered_valid.shortcut]

private def sampleTree : Shared :=
  let z := some 'z'
  let a := some 'a'
  let both := Tree.branch ⟨2,8,[a,z]⟩ (.leaf 4 (some z)) (.leaf 4 (some a))
  .branch ⟨4,16,[a,z]⟩ both both

private theorem order :
    let t := sampleTree
    let v := enabled [] none
    reuse v none (info t).keys = some (some 'a') ∧
      descend v 2 2 none t = some (2,some 'z') ∧
      descend v 10 2 none t = some (10,some 'z') ∧
      shortcut v 3 (Support.initial 2 t) (fun _ => seek v 3 2 t) = some (6,some 'a') := by
  decide

private theorem restored :
    let t := sampleTree
    let v := enabled [('z',false)] none
    let w := enabled [] none
    let p := Support.initial 2 t
    p = some (2,some 'z') ∧
      shortcut v 2 p (fun _ => seek v 2 2 t) = some (6,some 'a') ∧
      shortcut w 2 p (fun _ => seek w 2 2 t) = some (2,some 'z') := by
  decide

structure Work where
  nodes : Nat := 0
  tests : Nat := 0
  bindings : Nat := 0
  misses : Nat := 0
  member : Nat := 0
  deriving Repr

def Work.plus (x y : Work) : Work :=
  ⟨x.nodes+y.nodes,x.tests+y.tests,x.bindings+y.bindings,x.misses+y.misses,x.member+y.member⟩

def probes (env : Scope) (h : Linked.Binding) : List Key → Work
  | [] => {}
  | a::as =>
    let y : Work := {tests := 1,bindings := nameTests env a,
                     misses := if a.any (fun c => (env.lookup c).isNone) then 1 else 0}
    if enabled env h a then y else y.plus (probes env h as)

def examine (env : Scope) (h : Linked.Binding) (w : Option Key) (ks : List Key) : Work :=
  match w with
  | none => probes env h ks
  | some a =>
    let count := tests (· == a) ks
    if a ∈ ks then {member := count}
    else {probes env h ks with member := count}

def observe (env : Scope) (h : Linked.Binding) (hint : Bool) (k n : Nat) (w : Option Key) :
    Shared → Work
  | .empty => {nodes := 1}
  | .leaf _ e =>
    if k ≤ n then {examine env h w e.toList with nodes := 1} else {nodes := 1}
  | .branch s l r =>
    if n+s.width ≤ k then {nodes := 1} else
    let v := enabled env h
    let p := if k ≤ n then reuse v w s.keys else w
    let a : Work := if k ≤ n then {examine env h w s.keys with nodes := 1} else {nodes := 1}
    if k ≤ n && p.isNone then a else
    let next := if hint then p else none
    let b := a.plus (observe env h hint k n next l)
    if (seek v k n l).isSome then b
    else b.plus (observe env h hint k (n+(info l).width) next r)

def prep : Shared → Nat × Nat
  | .empty => (1,0)
  | .leaf _ e => (1,e.toList.length)
  | .branch s l r =>
    if s.keys.isEmpty then (1,0) else
    let a := prep l
    if (info l).keys.isEmpty then
      let b := prep r
      (1+a.1+b.1,1+a.2+b.2)
    else (1+a.1,1+a.2)

def Work.showRow (a : Work) := [a.nodes,a.tests,a.bindings,a.misses,a.member]

def prepare (s : Session) := Support.initial 2 s.cache.ordered.tree

def row (first : Option (Nat × Key)) (name : String) (s : Session) (k : Nat) : IO Unit := do
  let t := s.cache.ordered.tree
  let h := s.source.buffer.file.scope
  let env := s.env
  let v := enabled env h
  unless first == prepare s do throw (IO.userError "stale first event")
  let goal := scan k v format 2 s.source.buffer.file.body.rows
  let fallback := fun _ : Unit => seek v k 2 t
  unless pair s k == (goal,goal) && descend v k 2 none t == goal &&
      shortcut v k first fallback == goal do throw (IO.userError name)
  let b := observe env h false k 2 none t
  let p := observe env h false k 2 none s.cache.plain.tree
  let w := observe env h true k 2 none t
  let q : Work := match first with
    | none => {}
    | some (i,a) =>
      if i < k then b else
      let u := probes env h [a]
      if v a then u else u.plus b
  let base := sharedCost env h k 2 t
  unless (b.nodes,b.tests,b.bindings) == (base.visits,base.keys,base.lookups) do
    throw (IO.userError "count mismatch")
  let answer := goal.map fun x => (x.1,x.2.map Char.toNat)
  IO.println s!"{name} {k} {repr answer} {repr (prep t)} {p.showRow} {b.showRow} {w.showRow} {q.showRow}"

def display : IO Unit := do
  let first := start [] ⟨none,['z','a','z','b','z'].map useName⟩ 2
  let hidden := step first (.bind 'z' (some false))
  let exposed := step hidden (.bind 'z' none)
  let rebound := step exposed (.bind 'z' (some true))
  let originalQuery := row (prepare first)
  originalQuery "two" first 2
  originalQuery "inside" first 3
  originalQuery "last" first 18
  originalQuery "pastLastStart" first 19
  originalQuery "end" first 22
  originalQuery "hidden" hidden 2
  originalQuery "expose" exposed 2
  originalQuery "rebind" rebound 2
  originalQuery "retained" first 2
  let repeated := start [] ⟨none,['z','a','z','a'].map useName⟩ 2
  let splitQuery := row (prepare repeated)
  splitQuery "split" repeated 2
  splitQuery "second" repeated 6
  let edited := step repeated (patch 0 2 1 "s")
  unless edited.source.buffer.revision == 1 do throw (IO.userError "edit")
  unless prepare edited != prepare repeated do throw (IO.userError "edit retained the old first event")
  row (prepare edited) "changed" edited 2
  splitQuery "old" repeated 2
  let empty := start [] ⟨none,[]⟩ 2
  row (prepare empty) "silent" empty 2
  for rev in [false,true] do
    let is := List.range 512
    let xs := (if rev then is.reverse else is).map (useName ∘ letter)
    let s := start (is.map fun i => (letter i,false)) ⟨none,xs⟩ 2
    let a := step s (.bind (letter (if rev then 511 else 0)) none)
    let b := step s (.bind (letter (if rev then 0 else 511)) none)
    let orderedQuery := row (prepare s)
    orderedQuery s!"miss-{rev}" s 2
    orderedQuery s!"early-{rev}" a 2
    orderedQuery s!"late-{rev}" b 2
    orderedQuery s!"retained-{rev}" s 2

end StyleRepair.TextEdit.Names.Relative.Hints
