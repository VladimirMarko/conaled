import Examples.StyleFirsts
import Applications.Incremental.Affected

/-! Binding changes with and without collisions. -/
open Incremental.Ordered
namespace StyleRepair.TextEdit.Names.Relative.Touch
open Incremental.Postings Affected LocalFirst

def bucket : Key → Nat
  | none => 0
  | some c => c.toNat % 64

/-- An exact key bit for every Unicode scalar, reserving zero for an
unconditional event. -/
def position : Key → Nat
  | none => 0
  | some c => c.toNat+1

private theorem separate : Function.Injective position := by
  intro x y
  cases x <;> cases y <;> simp [position,Char.toNat_inj]

def renew (c : Char) (b : Bool) (e : Scope) : Scope :=
  Names.change e c (if b then none else some true)

theorem revised (c : Char) (b : Bool) (e : Scope) :
    Firsts.pre (renew c b e) = Function.update (Firsts.pre e) (some c) b := by
  funext key
  cases key with
  | none => rfl
  | some k =>
    by_cases h : k = c
    · subst k
      rw [Function.update_self]
      cases b <;> simp [Firsts.pre,enabled,resolve,renew,Names.change]
      grind
    · rw [Function.update_of_ne (mt Option.some.inj h)]
      simp only [Firsts.pre,enabled,renew,resolve_other e none c k _ h]

abbrev Marked := Segment Line (First Key × Bits)

def mark (slot : Key → Nat) (e : Scope) (i : Nat) (t : Marked) :=
  t.reweight (flags format slot (Firsts.pre e)) (miss i)

def refresh (slot : Key → Nat) (x : Marked × Scope) (edit : Char × Bool) : Marked × Scope :=
  let v := renew edit.1 edit.2 x.2
  (mark slot v (slot (some edit.1)) x.1,v)

theorem renew_answer (slot : Key → Nat) {xs : List Line} (edits : List (Char × Bool))
    {x : Marked × Scope} (valid : x.1.Represents (flags format slot (Firsts.pre x.2)) xs)
    (k n : Nat) :
    let y := edits.foldl (refresh slot) x
    queryWith Prod.fst (fun _ => true) k n y.1 =
      scan k (Firsts.pre (edits.foldl (fun e a => renew a.1 a.2 e) x.2)) format n xs := by
  induction edits generalizing x with
  | nil =>
    exact queryWith_eq format (MonoidHom.fst _ _) (v := Firsts.pre x.2)
      (w := Firsts.pre x.2) (g := fun _ => true) (fun _ => rfl) (fun _ => by simp) valid k n
  | cons a edits ih =>
    apply ih (x := refresh slot x a)
    apply Affected.repair format slot valid
    intro k hk
    simp only [refresh,revised]
    rw [Function.update_of_ne (fun h => hk (congrArg slot h))]

private theorem exact_renew (e : Scope) (xs : List Line) (edits : List (Char × Bool)) (k n : Nat) :
    let y := edits.foldl (refresh position) (Segment.prepare (flags format position (Firsts.pre e)) xs,e)
    queryWith Prod.fst (fun _ => true) k n y.1 =
      scan k (Firsts.pre (edits.foldl (fun e a => renew a.1 a.2 e) e)) format n xs :=
  renew_answer position edits (x := (Segment.prepare _ xs,e)) (Segment.prepare_spec _ _).1 k n

private theorem collision :
    position (some 'a') ≠ position (some 'á') ∧
    bucket (some 'a') = bucket (some 'á') ∧
    Firsts.pre (renew 'a' false []) (some 'á') = true ∧
    Firsts.pre (renew 'a' false []) (some 'a') = false := by
  exact ⟨fun h => (by decide : some 'a' ≠ some 'á') (separate h),by decide +kernel⟩

/-- Visits and tests, selected leaves, selected branches, and visibility charges. -/
structure Work where
  probes : Nat := 0
  leaves : Nat := 0
  joins : Nat := 0
  visibility : Nat := 0

def work (e : Scope) (i : Nat) : Marked → Work
  | .empty => {}
  | .leaf a v =>
    if miss i v then {probes := 1}
    else ⟨1,1,0,Firsts.bindWork e [a]⟩
  | .node _ v l r =>
    if miss i v then {probes := 1}
    else
      let a := work e i l
      let b := work e i r
      ⟨1+a.probes+b.probes,a.leaves+b.leaves,1+a.joins+b.joins,a.visibility+b.visibility⟩

def Work.add (x y : Work) : Work :=
  ⟨x.probes+y.probes,x.leaves+y.leaves,x.joins+y.joins,x.visibility+y.visibility⟩

def trial (xs : List Line) (c : Char) (rounds questions : Nat) : Except String (List Nat) := do
  let mut t := Segment.prepare (flags format bucket (Firsts.pre [])) xs
  let mut exactTree := Segment.prepare (flags format position (Firsts.pre [])) xs
  let mut actual : Work := {}
  let mut e : Scope := []
  let mut w : Work := {}
  let mut env := 0
  let mut ms : Array Firsts.Move := #[]
  let i := bucket (some c)
  let key := position (some c)
  unless key < 256 && xs.all (fun a => (format.key a).all (fun k => position k < 256)) do
    throw "wide key"
  for _ in [:rounds] do
    for b in [false,true] do
      let u := renew c b e
      env := env+e.length+u.length
      e := u
      let v := Firsts.pre e
      w := w.add (work e i t)
      t := mark bucket e i t
      actual := actual.add (work e key exactTree)
      exactTree := mark position e key exactTree
      let ref := scan 2 v format 2 xs
      unless queryWith Prod.fst (fun _ => true) 2 2 t == ref &&
          queryWith Prod.fst (fun _ => true) 2 2 exactTree == ref do
        throw "mismatch"
      ms := ms.push (.env e) |>.push (.ask 2 questions)
  let p ← Firsts.trial [] xs ms.toList
  let n := xs.length
  let j := n-1
  let raw := n+5*j+env+p[11]!
  let setup := n+5*j+env+Firsts.bindWork [] xs
  let full := setup+2*rounds*(2*n+5*j)+p[8]!-Firsts.bindWork [] xs+p[12]!
  let partialCost := setup+(2*n+j)+p[12]!+2*rounds+2*w.probes+
    3*w.leaves+5*w.joins+w.visibility
  let exactCost := setup+(5*n+4*j)+p[12]!+2*rounds+2*actual.probes+
    6*actual.leaves+8*actual.joins+actual.visibility
  return [n,rounds,questions,w.probes,w.leaves,w.joins,w.visibility,env,p[11]!,p[12]!,
    raw,full,partialCost,actual.probes,actual.leaves,actual.joins,actual.visibility,exactCost]

def reports := do
  let z := useName 'z'
  let a := useName 'a'
  let one := a :: List.replicate 63 z
  let last := List.replicate 63 z ++ [a]
  let scattered := (List.replicate 8 (a :: List.replicate 7 z)).flatten
  let many := List.replicate 64 a
  let dense := List.replicate 64 (useName 'á')
  return [← trial one 'a' 1 1,← trial one 'a' 16 32,← trial last 'a' 16 32,
    ← trial last 'm' 16 32,← trial scattered 'a' 16 32,
    ← trial many 'a' 16 1,← trial many 'a' 16 32,
    ← trial dense 'a' 16 32,← trial dense 'm' 16 32]

def display : IO Unit := do
  match reports with
  | .ok xs => for a in xs do IO.println s!"{a}"
  | .error why => throw (IO.userError why)

private theorem replay (e : Scope) (xs : List Line) (edits : List (Affected.Edit Line Key))
    (k n : Nat) :
    let x := (xs, Firsts.pre e)
    let s := edits.foldl (Affected.update format bucket) (Affected.build format bucket x)
    let y := edits.foldl Affected.change x
    LocalFirst.queryWith Prod.fst (fun _ => true) k n s.1 = scan k y.2 format n y.1 :=
  Affected.history format bucket _ _ _ _

private theorem snapshots :
    let x := Affected.build format bucket ([useName 'a',useName 'a'],Firsts.pre [])
    let next := Affected.update format bucket
    let y := next (next x (.touch (some 'a') false)) (.touch (some 'a') false)
    let z := next (next y (.set 0 (useName 'á'))) (.append [useName 'a'])
    let u := next z (.touch (some 'a') true)
    let read := fun (t : Affected.Store Line Key) i n =>
      LocalFirst.queryWith Prod.fst (fun _ => true) i n t.1
    read x 0 2 = some (2,some 'a') ∧
    read y 0 2 = none ∧ read z 0 7 = some (7,some 'á') ∧
    read z 8 7 = none ∧ read u 8 7 = some (12,some 'a') ∧
    read u 13 7 = some (16,some 'a') ∧ read x 3 2 = some (6,some 'a') := by
  decide +kernel
end StyleRepair.TextEdit.Names.Relative.Touch
