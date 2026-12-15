import Cache
namespace Ordered
open ScopedFamily StackMachine.Wiring

def skip : Job 2 := memo 0 fun u s => (s,u (some none))

def env (older : Nat) := extend (extend (n := 0) (fun _ : Bool => (Sum.inl 0 : Ref)) (.inl older)) (.inl 0)

def first := skip (env 0) {}
def second := skip (env 1) first.1

/-- Even with the same newest reference and row, an outer use can change. -/
private theorem newest_insufficient : env 0 none = env 1 none ∧ first.2 = .inl 0 ∧ second.2 = .inl 1 ∧
    second.1.entries.length = 2 ∧ (skip (env 0) second.1).1.hits = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩
