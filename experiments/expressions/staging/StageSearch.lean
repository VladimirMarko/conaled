import AdmitStage
import OpenStage
import Applications.Optimization.Joint

set_option autoImplicit false
set_option warningAsError true
namespace Staging
open Optimization.Joint

/-- Lifetime tariff. Calls are batches, reads count total dynamic indices.
The ordinary body is compiled once. -/
structure Profile where
  body : Nat
  calls : Nat
  reads : Nat
  invoke : Nat
  lookup : Nat
  emit : Nat

structure Bill where
  build : Nat
  setup : Nat
  use : Nat
  deriving Repr, DecidableEq

def Bill.total (b : Bill) := b.build+b.setup+b.use

def quote (j : Job) (p : Profile) (r : Trace) : Bill :=
  let build := p.body + 1 + extra r * p.emit
  match j with
  | .pulls n =>
    let d := extra r
    ⟨build,0,p.calls * (1 + n*p.invoke + d + 2*(n-d))⟩
  | .row =>
    if r = .materialize then ⟨build,8*p.invoke,p.reads*p.lookup⟩
    else ⟨build,0,p.reads*p.invoke⟩
  | .opaque => ⟨build,0,p.calls*p.invoke⟩

/-- Four constant-size candidates. No list of all depths is generated. -/
def choices (j : Job) (t : Target) : List Trace :=
  let d := match j with
    | .pulls k => min k (min t.growth t.expansion)
    | _ => 0
  [.duplicate,.ordinary,.materialize,.peel d]

def seek (j : Job) (t : Target) (p : Profile) (fuel : Nat) :=
  search (choices j t) (allowed j t) (fun r => (quote j p r).total) fuel

theorem ranked {j : Job} {t : Target} {p : Profile} {fuel : Nat} {r : Trace}
    (h : seek j t p fuel = .found r) :
    replay j t r = r ∧
    ∀ y ∈ (choices j t).take fuel, allowed j t y = true →
      (quote j p r).total ≤ (quote j p y).total := by
  obtain ⟨_,ok,low⟩ := found _ _ _ _ h
  exact ⟨by simp [replay,ok], low⟩

def fallback : Verdict Trace → Trace
  | .found r => r
  | _ => .ordinary

theorem table_saves (p : Profile) :
    (quote .row p .materialize).total < (quote .row p .ordinary).total ↔
    8*p.emit + 8*p.invoke + p.reads*p.lookup < p.reads*p.invoke := by
  simp [quote,Bill.total,extra]
  omega

/-- Per execution, charge a terminal check and separate loop dispatch and
call events. Each straight-line call avoids the loop dispatch. -/
def dispatch (fee : Nat) : Driver → Nat
  | .loop n => 1 + n*fee + 2*n
  | .next rest => 1 + fee + dispatch fee rest

private theorem dispatch_eq (fee k d : Nat) :
    dispatch fee (unfoldPrefix k d) = 1 + (k+d)*fee + d + 2*k := by
  induction d with
  | zero => simp [unfoldPrefix,dispatch]
  | succ d ih =>
    rw [unfoldPrefix,dispatch,ih]
    simp only [Nat.add_mul,Nat.one_mul]
    omega

theorem charged (p : Profile) (n : Nat) (t : Target) (r : Trace) :
    p.calls * dispatch p.invoke (driver n t r) =
      (quote (.pulls n) p (replay (.pulls n) t r)).use := by
  have ok := valid (.pulls n) t r
  unfold driver
  cases h : replay (.pulls n) t r with
  | ordinary => simp [dispatch,quote,extra]
  | peel d =>
    rw [h] at ok
    simp [allowed] at ok
    simp only [dispatch_eq, Nat.sub_add_cancel ok.2, quote, extra]
  | materialize | duplicate => rw [h] at ok; simp [allowed] at ok

end Staging
