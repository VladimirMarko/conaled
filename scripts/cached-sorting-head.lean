import Examples.CachedSortingHead

open Applications.Sorting.Head
open Resources.CachedSortingHead

abbrev Raw := Nat × Int

private def decode (x : Raw) : Int := x.2 - 10

private def display : Option Raw → String
  | none => "none"
  | some (tag, key) => s!"{tag}:{key}"

private def work (w : Work) : String := s!"{w.1}/{w.2}"

private def report (wrong : Bool) (name : String) (xs : List Raw)
    (expected : Option Raw) : IO Unit := do
  let old := select id decode xs
  let new := if wrong then Examples.CachedSortingHead.lastOnTies decode xs
    else (cachedSelection id decode).value xs
  let composed := run id decode xs
  let oldTrace := oldMeasured decode xs
  let newTrace := measured decode xs
  let sortTrace := sortingMeasured decode xs
  unless old == expected && new == expected && composed == expected &&
      oldTrace.1 == old && newTrace.1 == new && sortTrace.1 == composed do
    throw (IO.userError s!"{name}: expected {display expected}, old={display old}, new={display new}, sort={display composed}")
  IO.println s!"{name}:{display new};keys/comparisons:old={work oldTrace.2};cached={work newTrace.2};sort={work sortTrace.2}"

/-- Build increasing keys with a tail call; input construction is outside selection. -/
private def input : Nat → List Raw → List Raw
  | 0, acc => acc
  | n + 1, acc => input n ((n, (n : Int) + 10) :: acc)

def main (args : List String) : IO Unit := do
  match args with
  | mode :: count :: _ =>
    let n := count.toNat!
    let xs := input n []
    let start ← IO.monoNanosNow
    let out := if mode == "old-large" then select id decode xs
      else (cachedSelection id decode).value xs
    let elapsed := (← IO.monoNanosNow) - start
    let expected := if n == 0 then none else some (n - 1, ((n - 1 : Nat) : Int) + 10)
    unless out == expected do throw (IO.userError "large: wrong record")
    IO.println s!"large:n={n};result={display out};selection-ns={elapsed}"
  | _ =>
    let wrong := args == ["wrong"]
    report wrong "empty" [] none
    report wrong "singleton" [(3, 3)] (some (3, 3))
    report wrong "increasing" [(0, 11), (1, 12), (2, 13)] (some (2, 13))
    report wrong "decreasing" [(0, 13), (1, 12), (2, 11)] (some (0, 13))
    report wrong "ties" [(17, 15), (23, 15), (99, 15)] (some (17, 15))
    report wrong "duplicates" [(0, 7), (17, 15), (23, 15), (1, 14), (17, 15)]
      (some (17, 15))
    report wrong "decoded-tie" [(17, 15), (99, 15)] (some (17, 15))
    let big : Int := 2 ^ 100
    report wrong "big-integers" [(1, -big), (2, big), (3, big)] (some (2, big))
