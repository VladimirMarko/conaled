import Examples.StyleTouch

/-! Diagnostic dependencies follow the actual local lookup and fallback. -/
namespace StyleRepair.TextEdit.Names.Fallback
open Incremental.Ordered Incremental.Postings LocalFirst Affected

abbrev Env := Scope × Linked.Binding
abbrev Edit := Option Char × Linked.Binding

def change (e : Env) : Edit → Env
  | (none,b) => (e.1,b)
  | (some c,b) => (Names.change e.1 c b,e.2)

/-- The header is bit zero. Name events read their own scope entry,
including absence. An unresolved x additionally checks the header. -/
def inspect (e : Env) (all : Bool) : Key → Bool × Nat
  | none => (true,0)
  | some c =>
    let localBit := 2 ^ Relative.Touch.position (some c)
    let found := e.1.lookup c
    let extra := c == 'x' && (all || found.isNone)
    let visible := found.isNone && (!(c == 'x') || e.2.isNone)
    (visible,localBit ||| (if extra then 1 else 0))

theorem visible (e : Env) (all : Bool) (k : Key) :
    (inspect e all k).1 = enabled e.1 e.2 k := by
  cases k with
  | none => rfl
  | some c =>
    by_cases eq : c = 'x' <;> cases h : e.1.lookup c <;>
      simp [inspect,enabled,resolve,eq,h] at *

theorem stable (e : Env) (all : Bool) (k : Key) (d : Edit)
    (missed : (inspect e all k).2.testBit (Relative.Touch.position d.1) = false) :
    inspect e all k = inspect (change e d) all k := by
  cases k with
  | none => rfl
  | some c =>
    rcases d with ⟨_|a,b⟩
    · by_cases eq : c = 'x'
      · subst c
        cases h : e.1.lookup 'x' <;> simp [change,inspect,h,Relative.Touch.position] at *
      · simp [inspect,change,beq_eq_false_iff_ne.mpr eq]
    · have ne : c ≠ a := by
        rintro rfl
        simp [inspect,Nat.testBit_or] at missed
      have off := resolve_other e.1 none a c b ne
      simp [resolve] at off
      simp only [change,inspect,off]

/-- Every changed binding value is within the marked region, even when the
diagnostic projection cannot distinguish the two values. -/
theorem binding (e : Env) (all : Bool) (c : Char) (d : Edit)
    (changed : resolve e.1 e.2 c ≠ resolve (change e d).1 (change e d).2 c) :
    (inspect e all (some c)).2.testBit (Relative.Touch.position d.1) = true := by
  rcases d with ⟨_|a,b⟩
  · by_cases eq : c = 'x'
    · subst c
      cases h : e.1.lookup 'x' <;> simp [inspect,resolve,change,Relative.Touch.position,h] at *
    · simp [change,resolve,eq] at changed
  · by_cases eq : c = a
    · subst a; simp [inspect,Nat.testBit_or]
    · exact (changed (resolve_other e.1 e.2 a c b eq).symm).elim

private theorem affected (e : Env) (c : Char) (b : Linked.Binding)
    (h : resolve e.1 e.2 c ≠ resolve e.1 b c) :
    (inspect e false (some c)).2.testBit 0 = true :=
  binding e false c (none,b) h

abbrev Mark := First Key × Bits
abbrev Tree := Segment Line Mark

def measure (e : Env) (all : Bool) (a : Line) : Mark :=
  match format.key a with
  | none => (⟨format.width a, none⟩,⟨0⟩)
  | some k =>
    let answer := inspect e all k
    (⟨format.width a,if answer.1 then some (0,k) else none⟩,⟨answer.2⟩)

theorem first (e : Env) (all : Bool) (a : Line) :
    (measure e all a).1 = weight format (enabled e.1 e.2) a := by
  cases h : format.key a with
  | none => simp [measure,weight,h]
  | some k => simp [measure,weight,h,visible,Option.filter]

def refresh (all : Bool) (s : Tree × Env) (d : Edit) : Tree × Env :=
  let e := change s.2 d
  (s.1.reweight (measure e all) (miss (Relative.Touch.position d.1)),e)

theorem keep {xs : List Line} {all : Bool} {s : Tree × Env}
    (h : s.1.Represents (measure s.2 all) xs) (d : Edit) :
    (refresh all s d).1.Represents (measure (change s.2 d) all) xs := by
  apply (Segment.Represents.reweight h (g := measure (change s.2 d) all)
    (skip := miss (Relative.Touch.position d.1)) ?_ ?_).1
  · intro a off
    cases eq : format.key a with
    | none => simp [measure,eq]
    | some k =>
      simp only [measure,eq,miss,Bool.not_eq_true'] at off
      simp only [measure,eq,stable s.2 all k d off]
  · exact miss_mul _

def start (all : Bool) (xs : List Line) (e : Env) : Tree × Env :=
  (Segment.prepare (measure e all) xs,e)

def answer (t : Tree) (k n : Nat) := queryWith Prod.fst (fun _ => true) k n t

theorem history (xs : List Line) (all : Bool) (e : Env) (ds : List Edit) (k n : Nat) :
    let y := ds.foldl change e
    answer (ds.foldl (refresh all) (start all xs e)).1 k n =
      scan k (enabled y.1 y.2) format n xs := by
  suffices ∀ s : Tree × Env, s.1.Represents (measure s.2 all) xs →
      (ds.foldl (refresh all) s).1.Represents (measure (ds.foldl change s.2) all) xs by
    have h := this (start all xs e) (Segment.prepare_spec _ _).1
    exact queryWith_eq format (MonoidHom.fst _ _)
      (v := enabled (ds.foldl change e).1 (ds.foldl change e).2) (g := fun _ => true) (first _ all)
      (fun _ => by simp [start]) h k n
  induction ds with
  | nil => exact fun _ h => h
  | cons d ds ih => exact fun s h => ih (refresh all s d) (keep (s := s) h d)

theorem rendered (xs : List Line) (all : Bool) (e : Env) (ds : List Edit) (k n : Nat) :
    let y := ds.foldl change e
    render (answer (ds.foldl (refresh all) (start all xs e)).1 k n) =
      Incremental.Cursor.first k (report y.1 y.2 n xs) := by
  rw [history]
  exact scan_eq _ _ _ _ _

private theorem dependency_grows :
    let e : Env := ([('x',true)],some true)
    let e' := change e (some 'x',none)
    let e'' := change e' (none,none)
    let k := some 'x'
    (inspect e false k).1 = (inspect e' false k).1 ∧
    (inspect e false k).2.testBit 0 = false ∧
    (inspect e' false k).2.testBit 0 = true ∧
    (inspect e' false k).1 ≠ (inspect e'' false k).1 := by
  decide +kernel

private theorem prior_snapshot :
    let e : Env := ([('x',true)],some true)
    let xs := [useName 'x',useName 'a']
    let s := start false xs e
    let y := refresh false s (some 'x',none)
    let z := refresh false y (none,none)
    let masked := refresh false z (some 'x',some false)
    let read := fun t => answer t 2 2
    read y.1 = some (6,some 'a') ∧ read z.1 = some (2,some 'x') ∧
    read masked.1 = some (6,some 'a') ∧ read s.1 = some (6,some 'a') ∧
    miss 0 masked.1.effect = true ∧ miss 0 y.1.effect = false := by
  decide +kernel

private theorem checked_render (xs : List Line) (e : Env) (ds : List Edit) (k n : Nat) :
    let y := ds.foldl change e
    render (answer (ds.foldl (refresh false) (start false xs e)).1 k n) =
      Incremental.Cursor.first k (report y.1 y.2 n xs) :=
  rendered xs false e ds k n

/-- Suppress a leaf replacement when the visible event alone agrees.
The later header edit then misses the entire tree. -/
private theorem stale_skip :
    let xs := [useName 'x']
    let s := start false xs ([('x',true)],some true)
    let y := refresh false s (some 'x',none)
    let d : Edit := (none,none)
    let stale := refresh false (s.1,y.2) d
    answer y.1 2 2 = answer s.1 2 2 ∧
    answer stale.1 2 2 = none ∧ answer (refresh false y d).1 2 2 = some (2,some 'x') := by
  decide +kernel

open Relative

private def markedBill (all : Bool) (n j : Nat) (w : Touch.Work) :=
  5*n+4*j+2*w.probes+6*w.leaves+8*w.joins+w.visibility+
    (if all then 0 else n+w.leaves)

def trial (names : List Char) (initial : Env) (ds : List Edit) : Except String (List Nat) := do
  let xs := names.map useName
  let n := xs.length
  let j := n-1
  let origin := 2
  unless names.all (fun c => Touch.position (some c) < 256) && ds.all
    (fun d => Touch.position d.1 < 256) do throw "alphabet"
  let a := start false xs initial
  let b := start true xs initial
  let mut s := a
  let mut t := b
  let mut cost := 0
  let mut fresh := 0
  let mut u : Touch.Work := {}
  let mut v : Touch.Work := {}
  let mut resolved := 0
  let mut visibleRows := 0
  let mut masks := 0
  let mut firsts := 0
  let mut e := initial
  for d in ds do
    let next := change e d
    let i := Touch.position d.1
    cost := cost + (if d.1.isSome then e.1.length+next.1.length else 1)
    u := u.add (Touch.work next.1 i s.1)
    v := v.add (Touch.work next.1 i t.1)
    for c in names do
      let prior := inspect e false (some c)
      let after := inspect next false (some c)
      if resolve e.1 e.2 c != resolve next.1 next.2 c then resolved := resolved+1
      if prior.1 != after.1 then visibleRows := visibleRows+1
      if prior.2 != after.2 then masks := masks+1
    let old := answer s.1 origin origin
    e := next
    let vis := enabled e.1 e.2
    let rebuilt := Segment.prepare (weight format vis) xs
    fresh := fresh+2*n+5*j+Firsts.bindWork e.1 xs
    s := refresh false s d
    t := refresh true t d
    if answer s.1 origin origin != old then firsts := firsts+1
    for k in [origin,origin+1,origin+4*(n/2),origin+4*n] do
      let ref := scan k vis format origin xs
      unless answer s.1 k origin == ref && answer t.1 k origin == ref &&
        LocalFirst.query (fun _ => true) k origin rebuilt == ref do throw "order"
  let ref := scan origin (enabled initial.1 initial.2) format origin xs
  unless answer a.1 origin origin == ref && answer b.1 origin origin == ref do throw "snapshot"
  let setup := n+5*j+Firsts.bindWork initial.1 xs
  let common := setup+cost+4*(1+ds.length)
  let charge := fun all w => common+ds.length+markedBill all n j w
  return [n,ds.length,setup,cost,fresh,u.probes,u.leaves,u.joins,u.visibility,
    v.probes,v.leaves,v.joins,v.visibility,resolved,visibleRows,masks,firsts,
    common+fresh,charge true v,charge false u]

def reportsWith (run : List Char → Env → List Edit → Except String (List Nat)) := do
  let masked : Env := ([('x',true)],some true)
  let header : List Edit := [(none,none),(none,some true)]
  let localEdit : List Edit := [(some 'x',none),(some 'x',some false)]
  let churn := [localEdit.head!,header.head!,localEdit.getLast!,header.getLast!]
  let many := List.replicate 64 'x'
  let one := List.replicate 63 'z' ++ ['x']
  let few := (List.replicate 8 ('x' :: List.replicate 7 'z')).flatten
  let repeatEdits := fun (es : List Edit) => (List.replicate 16 es).flatten
  return [← run many masked header, ← run many masked (repeatEdits header),
    ← run many ([],none) (repeatEdits header),
    ← run one masked header, ← run one masked (repeatEdits header),
    ← run few masked (repeatEdits header),
    ← run one masked (repeatEdits localEdit),
    ← run one masked (repeatEdits churn),
    ← run many masked (repeatEdits churn),
    ← run few masked (repeatEdits (churn ++ header)),
    ← run many ([],none) (repeatEdits [(some 'z',some true),(some 'z',none)])]

def reports := reportsWith trial

def display : IO Unit := do
  match reports with
  | .ok rows => for row in rows do IO.println s!"{row}"
  | .error why => throw (IO.userError why)
