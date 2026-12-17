import Offer
import Interrupt
set_option autoImplicit false
set_option warningAsError true

namespace StreamBlocks.Pull
open FirstOrderCompiler Progress.Sequence

def position (z : CounterZip.Place) : Private two two := ⟨z.left,z.right,z.held⟩

theorem direct_match (z : CounterZip.Place) :
    (baseline none).base.tick (position z) =
      Sum.map (Option.map (Prod.map id position)) position
        (embed (CounterZip.program 2 3) z) := by
  rcases z with ⟨a,b,_|h⟩
  · by_cases e : (a.1+a.2) % 2 = 0 <;>
      simp [baseline,Offer.base,twin,keep,Pipeline.tick,position,Loop.tick,Loop.source,
        Counter.rich,Row.term,scale,offset,multiples,Demand.keep,Demand.more,through,
        pair,applyTo,eval,denote,num,test,lookup,embed,CounterZip.program,Pulls.pair,
        CounterZip.side,Progress.filterProducer,
        show ∀ v, (CounterZip.counter v).1 = v.1 + v.2 from fun _ => rfl,e] <;> rfl
  · by_cases e : (b.1+b.2) % 3 = 0 <;>
      simp [baseline,Offer.base,twin,keep,Pipeline.tick,position,Loop.tick,Loop.source,
        Counter.rich,Row.term,scale,offset,multiples,Demand.keep,Demand.more,through,
        pair,applyTo,eval,denote,num,test,lookup,embed,CounterZip.program,Pulls.pair,
        CounterZip.side,Progress.filterProducer,
        show ∀ v, (CounterZip.counter v).1 = v.1 + v.2 from fun _ => rfl,e] <;> rfl

open CounterZip

def actual (s : Place) (n : Nat) :=
  Pulls.run (sticky (generate (baseline none).selected).step)
    (some (projectAt (baseline none).base (baseline none).left.select.2
      (baseline none).right.select.2 (position s))) n

theorem replay (s : Place) (n : Nat) :
    actual s n =
    Prod.map id (some ∘ projectAt (baseline none).base (baseline none).left.select.2
      (baseline none).right.select.2 ∘ position) (Pulls.run (program 2 3) s n) := by
  have h : Simulates (embed (program 2 3)) (baseline none).base.tick position := direct_match
  exact runs (chain h (tick_small (baseline none).base (baseline none).left.select.2
    (baseline none).right.select.2)) s n

theorem hold :
    (actual start 6).2 = some (show Val Nat pos from ((3,3),(1,2))) ∧
    (actual paused 1).1 = [(2,3)] ∧
    (actual {paused with held := none} 3).1 = [(4,3)] := by
  rw [replay,replay,replay,six,seven,dropped]
  exact ⟨rfl,rfl,rfl⟩

theorem reread_cut :
    actual rewind 2 = actual paused 1 ∧ (actual rewind 1).1 ≠ (actual paused 1).1 := by
  simp only [replay,reread,seven]
  exact ⟨True.intro, by change [] ≠ [(2,3)]; decide⟩

end StreamBlocks.Pull
