import Examples.CachedSortingHead

open Applications.Sorting.Head
open Resources.CachedSortingHead

abbrev Raw := Nat × Int

private def decode (x : Raw) : Int := x.2 - 10

/-- The pre-#810 implementation, with both callbacks supplied at runtime. -/
@[noinline] def baselineCached (key : Int → Int) (decoder : Raw → Int)
    (xs : List Raw) : Option Raw :=
  Cached.result (xs.foldl (Cached.step (key ∘ decoder)) none)

/-- Keep the generic public route separate from arithmetic-specialized callers. -/
@[noinline] def genericCached (key : Int → Int) (decoder : Raw → Int)
    (xs : List Raw) : Option Raw :=
  cachedSelect key decoder xs

theorem genericCached_eq_baseline (key : Int → Int) (decoder : Raw → Int)
    (xs : List Raw) : genericCached key decoder xs = baselineCached key decoder xs :=
  cachedSelect_eq_fold key decoder xs

/-- Both callbacks remain runtime arguments through the singleton dispatch. -/
@[noinline] def genericFast (key : Int → Int) (decoder : Raw → Int)
    (xs : List Raw) : Option Raw :=
  cachedSelectFast key decoder xs

private def display : Option Raw → String
  | none => "none"
  | some (tag, key) => s!"{tag}:{key}"

private def work (w : Work) : String := s!"{w.1}/{w.2}"

private def report (wrong : Bool) (name : String) (xs : List Raw)
    (expected : Option Raw) : IO Unit := do
  let old := select id decode xs
  let new := if wrong then Examples.CachedSortingHead.lastOnTies decode xs
    else genericFast id decode xs
  let cached := genericCached id decode xs
  let baseline := baselineCached id decode xs
  let composed := run id decode xs
  let oldTrace := oldMeasured decode xs
  let newTrace := measured decode xs
  let fastTrace := measuredFast decode xs
  let sortTrace := sortingMeasured decode xs
  unless old == expected && new == expected && cached == expected &&
      baseline == expected && composed == expected &&
      oldTrace.1 == old && newTrace.1 == cached && fastTrace.1 == new &&
      sortTrace.1 == composed do
    throw (IO.userError s!"{name}: expected {display expected}, old={display old}, new={display new}, sort={display composed}")
  IO.println s!"{name}:{display new};keys/comparisons:old={work oldTrace.2};cached={work newTrace.2};fast={work fastTrace.2};sort={work sortTrace.2}"

/-- Build increasing keys with a tail call; input construction is outside selection. -/
private def input : Nat → List Raw → List Raw
  | 0, acc => acc
  | n + 1, acc => input n ((n, (n : Int) + 10) :: acc)

private def matched (seed : Nat) : IO Unit := do
  let scale : Int := (seed : Int) + 1
  let decoder := fun x : Raw => x.2 - (seed : Int)
  for n in [0, 1, 2, 64, 4096] do
    let xs := input n []
    for reverse in [false, true] do
      let key := fun x : Int => if reverse then -(x * scale) else x * scale
      let before := baselineCached key decoder xs
      let after := genericCached key decoder xs
      let fast := genericFast key decoder xs
      let expected := if n == 0 then none
        else if reverse then some (0, 10)
        else some (n - 1, ((n - 1 : Nat) : Int) + 10)
      let trace := measured (key ∘ decoder) xs
      let fastTrace := measuredFast (key ∘ decoder) xs
      unless before == expected && after == expected && fast == expected &&
          trace.1 == after && fastTrace.1 == fast &&
          trace.2 == (n, n - 1) && fastTrace.2 == (if n ≤ 1 then 0 else n, n - 1) do
        throw (IO.userError s!"matched: seed={seed};n={n};reverse={reverse}")
  let decoder := fun x : Raw => Int.ofNat (x.2 - (seed : Int)).natAbs
  let key := fun x : Int => x * scale
  let xs : List Raw := [(17, (seed : Int) - 9), (99, (seed : Int) + 9),
    (2, (seed : Int) + 2)]
  let expected := some (17, (seed : Int) - 9)
  unless baselineCached key decoder xs == expected &&
      genericCached key decoder xs == expected && genericFast key decoder xs == expected do
    throw (IO.userError "matched: noninjective decoder lost first raw tag")
  IO.println s!"matched:seed={seed};10-size/order-cases;noninjective-tie;counts=ok"

def main (args : List String) : IO Unit := do
  match args with
  | ["generic", seed] => matched seed.toNat!
  | mode :: count :: _ =>
    let n := count.toNat!
    let xs := input n []
    let start ← IO.monoNanosNow
    let out := if mode == "old-large" then select id decode xs
      else genericFast id decode xs
    let elapsed := (← IO.monoNanosNow) - start
    let expected := if n == 0 then none else some (n - 1, ((n - 1 : Nat) : Int) + 10)
    unless out == expected do throw (IO.userError "large: wrong record")
    IO.println s!"large:n={n};result={display out};selection-ns={elapsed}"
  | _ =>
    let wrong := args == ["wrong"]
    report wrong "empty" [] none
    report wrong "singleton" [(3, 3)] (some (3, 3))
    report wrong "two" [(0, 11), (1, 12)] (some (1, 12))
    report wrong "increasing" [(0, 11), (1, 12), (2, 13)] (some (2, 13))
    report wrong "decreasing" [(0, 13), (1, 12), (2, 11)] (some (0, 13))
    report wrong "ties" [(17, 15), (23, 15), (99, 15)] (some (17, 15))
    report wrong "duplicates" [(0, 7), (17, 15), (23, 15), (1, 14), (17, 15)]
      (some (17, 15))
    report wrong "decoded-tie" [(17, 15), (99, 15)] (some (17, 15))
    let big : Int := 2 ^ 100
    report wrong "big-integers" [(1, -big), (2, big), (3, big)] (some (2, big))
