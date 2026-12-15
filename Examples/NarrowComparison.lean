import Examples.NarrowCases

/-! Independent finite reference. Two slots and one order bit specify
the expected chronological records and physical frame separately.
Use only on the states reached from starts and the command alphabet
below. All keys are 0 or 1 and offers are from the old domain at
epoch zero. Malformed disks are separate controls in NarrowCases. -/
namespace Durability.Narrow.Trial
open Upgrade Publication

structure Table where
  x : Option Int := none
  y : Option Int := none
  yFirst : Bool := false
  current : Bool := false
  tag : Nat := 0
  deriving DecidableEq, Repr

def Table.rows (s : Table) : Rows :=
  let x := s.x.toList.map fun i => (⟨0,0,i⟩ : Row)
  let y := s.y.toList.map fun i => (⟨0,1,i⟩ : Row)
  if s.yFirst then y ++ x else x ++ y

def Table.atKey (s : Table) (k : Nat) := if k = 0 then s.x else s.y

def small (i : Int) := i == -128 || i == 0 || i == 127

def Table.give (s : Table) (o : Offer) : Answer × Table :=
  let x := o.row.payload
  let k := o.row.id
  match s.atKey k with
  | some old => (.submitted (if old == x then .replayed else .conflict),s)
  | none =>
    if s.current && !small x then (.refused,s)
    else if o.cut == .beforeCommit then (.submitted .interrupted,s)
    else
      let t := if k == 0 then {s with x := some x} else
        {s with y := some x,yFirst := s.x.isNone}
      (.submitted (if o.cut == .complete then .published else .interrupted),
        {t with tag := s.tag+1})

def Table.go (s : Table) : Cmd → Reply × Table
  | .get k => ((none,.value (s.atKey k)),s)
  | .submit o =>
    let u := s.give o
    ((none,u.1),u.2)
  | .change o c =>
    let (r,t) := match o with
      | none => (none,s)
      | some q =>
        let u := s.give q
        (some u.1,u.2)
    if s.current then ((r,.already),t)
    else if !(s.x.all small && s.y.all small) then ((r,.refused),t)
    else match c with
    | .copying | .staged => ((r,.lost),t)
    | .lost | .complete =>
      if s.x.isSome != t.x.isSome || s.y.isSome != t.y.isSome then ((r,.stale),t)
      else ((r,if c == .lost then .lost else .switched),{t with tag := t.tag+1,current := true})

def Table.expected (s : Table) : State := ⟨s.current,s.tag,s.rows⟩

def Table.render (s : Table) : Disk :=
  let cell := fun k i =>
    (⟨0,k,if i == (-128 : Int) then -128 else if i == 127 then 127 else 0⟩ : Record Int8)
  let frame := match s.x,s.y with
    | none, none => (0,[])
    | some i, none => (1,[cell 0 i])
    | none,some j => (1,[cell 1 j])
    | some i,some j =>
      (2,if s.yFirst then [cell 0 i,cell 1 j] else [cell 1 j,cell 0 i])
  ⟨s.current,s.tag,if s.current then .bytes frame else .old s.rows⟩

def values : List Int := [-129,-128,0,127,128]

def starts : List Table :=
  [{tag := 0}] ++ (values.flatMap fun i =>
    [{ x := some i,tag := 1 },{ y := some i,yFirst := true,tag := 1 }]) ++
    (values.flatMap fun i => values.flatMap fun j =>
      [false,true].map fun first => ⟨some i,some j,first,false,2⟩)

def offers : List Offer :=
  [0,1].flatMap fun k => values.flatMap fun i =>
    [Cut.beforeCommit,.beforeAck,.complete].map fun c => ⟨⟨0,k,i⟩,c⟩

def races := (none :: offers.map some).flatMap fun o =>
  [Window.copying,.staged,.lost,.complete].map (Cmd.change o)

def commands := [Cmd.get 0,.get 1] ++ offers.map Cmd.submit ++ races

def agrees (s : Table) (c : Cmd) (result : Option (Reply × Disk)) : Bool :=
  let (r,t) := s.go c
  let (w,z) := step s.expected c
  match result with
  | none => false
  | some (a,d) =>
    r == w && w == a && z == t.expected && d == t.render && recover d == some z &&
    inspect z 0 == t.x && inspect z 1 == t.y

private def label : Cmd → String
  | .get i => s!"read {i}"
  | .submit o => s!"offer {o.row.id} {o.row.payload} {repr o.cut}"
  | .change o c =>
    let race := o.map fun e => (e.row.id,e.row.payload,e.cut)
    s!"switch {repr race} {repr c}"

private def check (s : Table) (c : Cmd) : IO Unit := do
  unless agrees s c (runDisk s.render c) do
    throw (IO.userError s!"transition mismatch from {repr s} on {label c}")

/-- Feed the two weakened selections back through the ordinary
comparison. Keep their smallest witnesses even on a passing run. -/
private def mutations : IO Unit := do
  let a : Table := {tag := 0}
  let d := a.render
  let c := Cmd.change (some Cases.lost) .complete
  let u := (offer Cases.initial Cases.lost).2
  let lost := Cases.unchecked (prepare d) (encode u)
  let corrupt := {d with active := true}
  unless recover lost == some ⟨true,2,[]⟩ && (recover corrupt).isNone do
    throw (IO.userError "expected a readable stale frame and an unreadable split frame")
  if agrees a c (some ((some (.submitted .interrupted),.switched),lost)) ||
      agrees a (.change none .lost) (some ((none,.lost),corrupt)) then
    throw (IO.userError "comparison missed a broken selection")
  -- Preserve both replies and the two keyed reads but reverse the order.
  let full : Table := ⟨some 0,some 127,false,false,2⟩
  let reversed := {full with yFirst := true,current := true,tag := 3}
  if agrees full (.change none .complete) (some ((none,.switched),reversed.render)) ||
      agrees a c (some ((some (.submitted .interrupted),.stale),d)) then
    throw (IO.userError "comparison missed a changed journal under the same replies")
  IO.println "stale install after (0,0) lost the row, tag-only switch failed recovery on empty"

def sweep : IO Unit := do
  unless starts.length == 61 && starts.eraseDups.length == 61 &&
      races.length == 124 && races.eraseDups.length == 124 &&
      commands.length == 156 && commands.eraseDups.length == 156 do
    throw (IO.userError "incorrect alphabet")
  let mut reached : List Table := []
  let mut switched := 0
  let mut stale := 0
  let mut refused := 0
  let mut plain := 0
  for s in starts do
    unless recover s.render == some s.expected do throw (IO.userError s!"bad start {repr s}")
    for c in races do
      check s c
      let (r,t) := s.go c
      unless reached.contains t do reached := t :: reached
      if let .change o .complete := c then
        match r.2 with
        | .switched =>
          switched := switched+1
          if o.isNone then plain := plain+1
        | .stale => stale := stale+1
        | .refused => refused := refused+1
        | _ => throw (IO.userError "unexpected completed attempt")
  unless (switched,stale,refused,plain) == (695,80,1116,25) && reached.length == 86 do
    throw (IO.userError s!"unexpected census {(switched,stale,refused,plain,reached.length)}")
  for t in reached do
    for c in commands do
      check t c
      unless reached.contains (t.go c).2 do
        throw (IO.userError s!"escaped reached states from {repr t} on {label c}")
  let n := starts.length * races.length
  IO.println s!"completed {(switched,stale,refused)}, no-race conversions {plain}"
  IO.println s!"initial schedules {n}, closed transitions {reached.length * commands.length}"
  IO.println s!"traces by suffix length {(n,n*commands.length,n*commands.length^2)}"
  mutations

end Durability.Narrow.Trial
