import Examples.StyleFallback

/-! Hold both forced visibility modes for x and choose at the root. -/
namespace StyleRepair.TextEdit.Names.Gate
open Incremental.Ordered Incremental.Postings LocalFirst Affected Relative

def mode (e : Fallback.Env) (showX : Bool) (k : Key) :=
  if k = some 'x' then showX else enabled e.1 none k

theorem exact_mode (e : Fallback.Env) :
    mode e (enabled e.1 e.2 (some 'x')) = enabled e.1 e.2 := by
  funext k
  cases k with
  | none => rfl
  | some c => by_cases h : c = 'x' <;> simp [mode,enabled,resolve,h]

abbrev Tree := Fallback.Tree
def side (e : Fallback.Env) (showX : Bool) := flags format Touch.position (mode e showX)

/-- Both trees consume the same updated environment. -/
def step (showX : Bool) (t : Tree) (next : Fallback.Env) (d : Fallback.Edit) : Tree :=
  match d.1 with
  | none => t
  | some c => if c = 'x' then t else
      t.reweight (side next showX) (miss (Touch.position (some c)))

theorem step_ok {showX : Bool} {t : Tree} {e : Fallback.Env} {xs : List Line}
    (h : t.Represents (side e showX) xs) (d : Fallback.Edit) :
    (step showX t (Fallback.change e d) d).Represents (side (Fallback.change e d) showX) xs := by
  rcases d with ⟨_|c,b⟩
  · exact h
  by_cases eq : c = 'x'
  · subst c
    have same : mode (Fallback.change e (some 'x',b)) showX = mode e showX := by
      funext k
      cases k with
      | none => rfl
      | some a =>
        by_cases hx : a = 'x'
        · simp [mode,hx]
        · simp [mode,Fallback.change,enabled,resolve_other e.1 none 'x' a b hx]
    simpa only [step,ite_true,side,same] using h
  · simp only [step,eq,ite_false]
    apply Affected.repair format Touch.position h
    intro k away
    cases k with
    | none => rfl
    | some a =>
      have ne : a ≠ c := by rintro rfl;exact away rfl
      simp [mode,Fallback.change,enabled,resolve_other e.1 none c a b ne]

abbrev State := Fallback.Env × Tree × Tree

def init (e : Fallback.Env) (xs : List Line) : State :=
  (e,Segment.prepare (side e true) xs,Segment.prepare (side e false) xs)

def update (s : State) (d : Fallback.Edit) : State :=
  let next := Fallback.change s.1 d
  (next,step true s.2.1 next d,step false s.2.2 next d)

def choose (s : State) : Tree :=
  if enabled s.1.1 s.1.2 (some 'x') then s.2.1 else s.2.2

theorem history (xs : List Line) (e : Fallback.Env) (ds : List Fallback.Edit) (k n : Nat) :
    let y := ds.foldl Fallback.change e
    Fallback.answer (choose (ds.foldl update (init e xs))) k n =
      scan k (enabled y.1 y.2) format n xs := by
  suffices ∀ t u : Tree, t.Represents (side e true) xs → u.Represents (side e false) xs →
      Fallback.answer (choose (ds.foldl update (e,t,u))) k n =
        scan k (enabled (ds.foldl Fallback.change e).1 (ds.foldl Fallback.change e).2) format n xs from
    this _ _ (Segment.prepare_spec _ _).1 (Segment.prepare_spec _ _).1
  induction ds generalizing e with
  | nil =>
    intro t u ht hu
    have v : (choose (e,t,u)).Represents (flags format Touch.position (enabled e.1 e.2)) xs := by
      rw [←exact_mode e]
      unfold choose
      split <;> rename_i h
      · rw [show enabled e.1 e.2 (some 'x') = true from h]
        exact ht
      · rw [show enabled e.1 e.2 (some 'x') = false from Bool.eq_false_iff.mpr h]
        exact hu
    exact queryWith_eq format (MonoidHom.fst _ _) (w := enabled e.1 e.2) (v := enabled e.1 e.2)
      (g := fun _ => true) (fun _ => rfl) (fun _ => by simp) v k n
  | cons d ds ih =>
    intro t u ht hu
    exact ih (Fallback.change e d) _ _ (step_ok ht d) (step_ok hu d)

/-- Keep the selected root with each immutable version. -/
def retain (s : State) := (s,choose s)

def advance (s : State × Tree) (d : Fallback.Edit) := retain (update s.1 d)

theorem retained (s : State) (ds : List Fallback.Edit) :
    ds.foldl advance (retain s) = retain (ds.foldl update s) :=
  List.foldl_hom retain (g₁ := update) (g₂ := advance) (fun _ _ => rfl)

private theorem branch (xs : List Line) (e : Fallback.Env) (ds es : List Fallback.Edit) (k n : Nat) :
    let u := ds.foldl advance (retain (init e xs))
    let y := (ds++es).foldl Fallback.change e
    Fallback.answer (es.foldl advance u).2 k n = scan k (enabled y.1 y.2) format n xs := by
  intro u y
  unfold u
  rw [← List.foldl_append,retained]
  exact history xs e (ds++es) k n

private theorem independent (e : Fallback.Env) (xs : List Line)
    (ds : List Fallback.Edit) (k n : Nat) :
    let y := ds.foldl Fallback.change e
    render (Fallback.answer (choose (ds.foldl update (init e xs))) k n) =
      Incremental.Cursor.first k (report y.1 y.2 n xs) := by
  rw [history]
  exact scan_eq _ _ _ _ _

private theorem stale :
    let xs := [useName 'x',useName 'z']
    let s := init ([('x',true)],some true) xs
    let t := update (update s (some 'x',none)) (none,none)
    let u := update t (some 'z',some true)
    let w := update u (none,some false)
    let read := fun a => Fallback.answer (choose a) 2 2
    read s = some (6,some 'z') ∧ read t = some (2,some 'x') ∧ read w = none ∧
      Fallback.answer (choose u) 3 2 = none ∧
      Fallback.answer (choose t) 3 2 = some (6,some 'z') := by
  decide +kernel

def lookupFee (e : Fallback.Env) := Firsts.bindWork e.1 [useName 'x']

def compare (names : List Char) (e : Fallback.Env) (ds : List Fallback.Edit) :
    Except String (List Nat) := do
  let ref ← Fallback.trial names e ds
  let n := names.length
  let j := n-1
  let xs := names.map useName
  let s := init e xs
  let fixed := n + Firsts.bindWork e.1 ((names.filter (· != 'x')).map useName)
  let setup := 2*(n+5*j+fixed+5*n+4*j)
  let mut current := s
  let mut cost := 0
  let mut lookups := lookupFee e
  let mut u : Touch.Work := {}
  let mut ordinary := 0
  for d in ds do
    let next := update current d
    let env := next.1
    cost := cost + (if d.1.isSome then current.1.1.length+env.1.length else 1)
    lookups := lookups + lookupFee env
    if let some c := d.1 then
      if c != 'x' then
        ordinary := ordinary+1
        u := u.add (Touch.work env.1 (Touch.position d.1) current.2.1)
        u := u.add (Touch.work env.1 (Touch.position d.1) current.2.2)
    for k in [2,3,2+4*(n/2),2+4*n] do
      unless Fallback.answer (choose next) k 2 == scan k (enabled env.1 env.2) format 2 xs do
        throw "gate"
    current := next
  unless Fallback.answer (choose s) 2 2 == scan 2 (enabled e.1 e.2) format 2 xs do
    throw "initial"
  let changes := 2*ds.length + 2*(ds.filter (·.1.isSome)).length + 2*ordinary + 2*u.probes+7*u.leaves+8*u.joins+u.visibility
  let question := 5*(ds.length+1)+lookups
  let total := setup+cost+changes+question
  return ref.drop 17 ++ [setup,changes,lookups,total,u.leaves,u.joins]

def reports := do
  let common ← Fallback.reportsWith compare
  let masked : Fallback.Env := ([('x',true)],some true)
  let one := List.replicate 63 'z' ++ ['x']
  let few := (List.replicate 8 ('x' :: List.replicate 7 'z')).flatten
  let repeatEdits := fun (es : List Fallback.Edit) => (List.replicate 16 es).flatten
  return common ++ [
    ← compare one masked (repeatEdits [(some 'z',some true),(some 'z',none)]),
    ← compare few ([],some true) (repeatEdits [(some 'z',some true),(none,none),(some 'z',none),(none,some true)])]

def repeated (n : Nat) (names : List Char) (initial : Fallback.Env) (edits : List Fallback.Edit) :
    Except String (List Nat) := do
  let [full,all,select,_,_,lookups,lazyFee,_,_] ← compare names initial edits | throw "shape"
  let xs := names.map useName
  let a := retain (init initial xs)
  let trail := edits.scanl advance a
  for (s,q) in trail do
    let expected := scan 2 (enabled s.1.1 s.1.2) format 2 xs
    for _ in [:n+1] do
      unless Fallback.answer (choose s) 2 2 == expected &&
          Fallback.answer q 2 2 == expected do throw "retained"
  let more := 4*n*trail.length
  return [full+more,all+more,select+more,lazyFee+more+n*(lookups+trail.length),
    lazyFee+more+trail.length]

def stress := do
  let names := List.replicate 64 'x'
  let edits := (List.replicate 16 [(none,none),(none,some false)] : List (List Fallback.Edit)).flatten
  let scope : Fallback.Env := ((List.range 128).map fun i => (Char.ofNat (128+i),false),none)
  return [← repeated 0 names scope edits,← repeated 31 names scope edits,
    ← repeated 31 names ([],none) edits,
    ← repeated 31 (List.replicate 63 'z' ++ ['x']) scope edits,
    ← repeated 31 (List.replicate 64 'z') scope edits]

def display : IO Unit := do
  for trial in [reports, stress] do
    match trial with
    | .ok rows => for row in rows do IO.println s!"{row}"
    | .error why => throw (IO.userError why)

end StyleRepair.TextEdit.Names.Gate
