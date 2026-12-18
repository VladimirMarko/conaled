import StreamModels
import StreamRequest

set_option autoImplicit false
set_option warningAsError true

namespace ClockLaw
open StreamBlocks StreamBlocks.Pull FirstOrderCompiler Progress.Sequence

/-- Recover the existing optimizer's input certificate from the semantic edge. -/
theorem eligible (p : Nat) : (twin p).Eligible :=
  (twin p).necessary clock.advance fun z => (clock.project z.1 z.2).symm

def side (p : Nat) := (twin p).reduce (eligible p)
def source := (baseline none).base
def small := optimize source (side 2) (side 3)

theorem agreement :
    meaning (Pull.generate small).step (Pull.generate small).beginAt = source.ideal :=
  small_sequence source (side 2) (side 3)

theorem interrupted (ns : List Nat) :
    let code := Pull.generate small
    ns.foldl (Pulls.resume (sticky code.step)) ([],some code.beginAt) =
      Prod.map id (Option.map (projectAt source (side 2) (side 3)))
        (ns.foldl (Pulls.resume (sticky source.tick)) ([],some source.beginAt)) :=
  small_replay source (side 2) (side 3) ns

def advanceCode (a : R) := (lower wheel edge.lhs [] 0 a ()).1

theorem advance_eq (a : R) : advanceCode a = wheel.advance a := by
  unfold advanceCode
  rw [compiled]
  exact congrArg wheel.advance (zero_add a)

def dial (p : Nat) : Step R R := fun a =>
  if a.val % p = 0 then .inl (some (a,advanceCode a)) else .inr (advanceCode a)

def display := pair (dial 2) (dial 3)
def readout := Prod.map residue residue
def view (s : Private .base .base) : Cursor R R R :=
  ⟨residue s.left,residue s.right,s.held.map residue⟩

private theorem gate (n p : Nat) (h : p ∣ 6) :
    (residue n).val % p = n % p := by
  rw [residue,ZMod.val_natCast,Nat.mod_mod_of_dvd _ h]

private theorem tick (p n : Nat) :
    (side p).target.tick n =
      if n % p = 0 then .inl (some (n,n+1)) else .inr (n+1) := by
  simp [side,Counter.reduce,Counter.small,twin,multiples,Loop.tick,Loop.source,
    through,Demand.more,Demand.keep,applyTo,eval,denote,num,test,lookup,offset,scale]
  by_cases h : n % p = 0 <;> simp [h]

theorem change : Simulates (through (some ∘ readout) small.tick) display view := by
  rintro ⟨a,b,_|c⟩
  · by_cases h : a % 2 = 0 <;>
      simp [view,display,pair,dial,advance_eq,gate a 2 (by decide),small,optimize,Pipeline.tick,
        through,tick,h,show ∀ n, residue (n+1) = wheel.advance (residue n)
          from reduce.advance]
  · by_cases h : b % 3 = 0 <;>
      simp [view,display,pair,dial,advance_eq,gate b 3 (by decide),small,optimize,Pipeline.tick,
        through,tick,h,readout,source,baseline,Offer.base,keep,applyTo,eval,lookup,
        show ∀ n, residue (n+1) = wheel.advance (residue n) from reduce.advance]

open SquareKit.PartialSpine

theorem external :
    meaning display (view small.beginAt) =
      Observations.map readout (meaning (Pull.generate small).step (Pull.generate small).beginAt) ∧
    meaning display (view small.beginAt) = Observations.map readout source.ideal := by
  have h := change.meaning_eq small.beginAt
  rw [map_square,small.sequence,← Pull.sequence small] at h
  exact ⟨h,by rw [agreement] at h; exact h⟩

abbrev changed := Reading.replacement

theorem obstruction :
    total (0,1) = total (1,0) ∧
    total (applyTo changed.left.rich.update (0,1)) = 3 ∧
    total (applyTo changed.left.rich.update (1,0)) = 4 ∧
    ¬ ∃ f : Nat → Nat, ∀ z, f (total z) = total (applyTo changed.left.rich.update z) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  rintro ⟨f,h⟩
  exact refuse 2 f h

theorem fallback :
    changed.selected = optimize changed.base (retainLoop (rapid 2).rich) (side 3) ∧
    meaning (Pull.generate changed.selected).step (Pull.generate changed.selected).beginAt =
      changed.base.ideal :=
  ⟨rfl,changed.ideal_eq⟩

def alternate :=
  (Pulls.run (sticky display) (some (view small.beginAt)) 14).1.map
    (fun p => (p.1.val,p.2.val))

end ClockLaw
