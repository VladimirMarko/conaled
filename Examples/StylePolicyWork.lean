import Examples.StylePolicyCases

/-! Price each attempted stage, even if its selector is never installed.
Only append-triggered batches replace sequential flush charges. -/
namespace StyleRepair.Publication.Restart.Maintenance
open Durability Durability.Publication Journal Handoff Suffix
open Evolution

structure Traffic where
  work : Work
  append : Grouped.Cost := {}
  retry : Grouped.Cost := {}
  retryReads : Nat := 0
  reversePeak : Nat := 0
  reloadPeak : Nat := 0
  flags : Nat := 0
  merges : Nat := 0
  deriving Repr

def reverseSize {P : Type} (d : Directory P) (k : Key) :=
  if (Search.PositiveTrie.lookup (address k) d.table).isSome then 0 else d.recent.length

def reversal (i : Image) (x : Bank.Command) :=
  match select i,x with
  | some (.first d),.offer q _ => reverseSize d q.key
  | some (.last d),.offer q _ => reverseSize d q.key
  | _,_ => 0

def stageRetry (t : Traffic) (i : Image) :=
  let cost := fun {P : Type} (d : Directory P) =>
    {t with retry := Grouped.price t.retry d,retryReads := t.retryReads + d.recent.length}
  match select i with
  | some (.first d) => cost d
  | some (.last d) => cost d
  | none => t

def account (t : Traffic) (period : Nat) (j : Root) (s : Owner) (a : Request) (u : Result) :=
  let x := (issue a.action).1
  let w := charge t.work period j.image s x
  let v := {t with work := w,append := Grouped.count t.append period j.image s x
                   reversePeak := max t.reversePeak (reversal j.image x)
                   reloadPeak := max t.reloadPeak (w.scans - t.work.scans)}
  match u.attempted with
  | .skip => v
  | .remember _ => {v with flags := v.flags + a.ok.toNat}
  | .merge =>
    let i := (send period j.image a.action).2
    {stageRetry v i with merges := v.merges + a.ok.toNat}

def totals (t : Traffic) : Work :=
  {t.work with
    maintenance := t.work.maintenance - t.append.separateReads + t.append.oldReads + t.retry.oldReads
    paths := t.work.paths - t.append.separateWrites + t.append.writes + t.retry.writes
    fetches := t.work.fetches + t.retryReads
    tailReads := t.work.tailReads + t.retryReads}

def price (period : Nat) (r : Rule) (j : Root) (t : Traffic) :
    List Request → Option (Root × Traffic)
  | [] => some (j,t)
  | a :: as => do
    let s ← reload j.image.disk
    let u := dispatch period r j a
    guard (u.reply == some (step s a.action).1)
    price period r u.root (account t period j s a u) as

def initialTraffic : Traffic :=
  { work := buildCost {scans := 1} (.first [prior]), reloadPeak := 1 }

def trial (period : Nat) (r : Rule) (xs : List Request) :=
  price period r origin initialTraffic xs

def hot (k : Nat) : Request :=
  ⟨.offer ⟨⟨8,k,after⟩,Remote.oldPacket,.beforeAck⟩,true⟩

def burst (k n : Nat) := requests (Warm.interruptions 31) ++ List.replicate n (hot k)

def report (p : Nat) (r : Rule) (xs : List Request) : IO Unit := do
  let some (j,t) := trial p r xs | throw (IO.userError "unexpected reply or reload failure")
  let w := totals t
  if r == .fixed then
    let some (ref,_,_,_,_,_) := Grouped.trial p (xs.map Request.action)
      | throw (IO.userError "grouped replay failed")
    unless ref == w do throw (IO.userError "baseline accounting mismatch")
  let costs := (w.scans,w.fetches,w.probes,w.tailReads,w.maintenance,w.paths,w.tails)
  let writes := (t.flags,t.merges,t.retry.batches,t.retry.writes)
  let peaks := (t.reversePeak,max t.append.maxScratch t.retry.maxScratch,t.reloadPeak)
  IO.println s!"{p} {repr r} {costs} {writes} {peaks} {(retained j.image,j.image.disk.pages.next)}"

def matrix : IO Unit := do
  for p in [1,8,64] do
    for r in [Rule.fixed,.immediate 2,.second,.volatile] do
      report p r (burst 30 128)
  for (label,xs) in [("stop",burst 30 1),("oldest",burst 0 128),
        ("failed",burst 30 0 ++ [{hot 30 with ok := false}] ++ List.replicate 127 (hot 30)),
        ("phase",phaseTrial),("reset",burst 30 1 ++ [indexed,hot 30,hot 30]),
        ("abandon",requests (Warm.interruptions 32))] do
    IO.println label
    for r in [Rule.fixed,.immediate 1,.immediate 2,.second] do
      report 64 r xs

open RetryChoice

private theorem factor_three :
    3*(10 + optimum 9 0 31) < 10 + buy 9 0 31 0 ∧
    3*(10 + optimum 9 41 31) < 10 + defer 9 41 :=
  loss (k := 3) (extra := 9) (fee := 31) (by decide) (by decide)

def checkLoss : IO Unit := do
  let some (j,_) := trial 64 .fixed (burst 9 0) | throw (IO.userError "setup failed")
  for n in [0,41] do
    let xs := List.replicate (n+1) (hot 9)
    for (r,want) in [(Rule.fixed,10 + defer 9 n),(.immediate 2,10 + buy 9 n 31 0)] do
      let some (_,t) := price 64 r j { work := {} } xs | throw (IO.userError "lookup failed")
      let w := totals t
      unless w.fetches == want do throw (IO.userError "suffix model mismatch")
      IO.println s!"{n+1} requests {repr r} fetches {w.fetches} steps {w.tailReads} writes {w.paths}"

end StyleRepair.Publication.Restart.Maintenance
