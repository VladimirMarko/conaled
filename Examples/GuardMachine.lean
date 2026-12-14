import Examples.GuardChoice

namespace SquareKit.NativeBit.Semantics.Feeds.Guards
open FlagPacket FirstOrderCompiler StackMachine

def which (g : Bool) : Switch := if g then .fresh else .original

def result (x : Nat) (b : Bool) := (x+1, pick b (x+1))

theorem result_inj (x : Nat) : Function.Injective (result x) := by
  intro a b
  cases a <;> cases b <;> simp [result, pick, value]

namespace Choice

variable {tail : List Ty}

def code (tail : List Ty) : Choice → Flow Prim (context Three) tail Fields tail
  | .leaf k => (Plan.mk 0 .original (if k then .keep else .zero)).machine tail
  | .ask g y n => .seq (.note g) (.seq (.block (StackMachine.retain (flag (which g)) tail))
      (.branch (y.code tail) (n.code tail)))

def run (p : Choice) (x : Nat) (r : Input) (z : Stack Nat tail) :=
  (p.code tail).execute interpret flagTest (runtime x r.1 r.2, z)

theorem tests (g : Bool) (r : Input) (x : Nat) :
    flagTest (eval interpret (flag (which g)) (runtime x r.1 r.2)) = get r g := by
  cases g <;> exact flag_input _

theorem branch (k : Flow Prim (.prod (context Three) .base) tail Fields tail)
    (g : Bool) (x : Nat) (r : Input) (z : Stack Nat tail) :
    let ρ := runtime x r.1 r.2
    let y := k.execute interpret flagTest ((ρ, eval interpret (flag (which g)) ρ), z)
    let f := Flow.seq (.note g) (.seq (.block (StackMachine.retain (flag (which g)) tail)) k)
    (f.execute interpret flagTest (ρ, z)).1 = y.1 ∧
    (f.execute interpret flagTest (ρ, z)).2.route = y.2.route ∧
    (f.execute interpret flagTest (ρ, z)).2.marks = g :: y.2.marks := by
  simp only [Flow.execute, Flow.Log.thenDo, List.nil_append, List.singleton_append]
  rw [run_retain interpret (flag (which g)) (runtime x r.1 r.2) z]
  exact ⟨rfl, rfl, rfl⟩

theorem executed (p : Choice) (x : Nat) (r : Input) (z : Stack Nat tail) :
    (p.run x r z).1 = (result x (p.read r).keep, z) ∧
    (p.run x r z).2.route = (p.read r).route ∧
    (p.run x r z).2.marks = (p.read r).guards := by
  unfold run
  induction p with
  | leaf k =>
    cases k <;> simp only [code, Plan.machine, Flow.execute]
    · exact ⟨eager .zero _ _, rfl, rfl⟩
    · exact ⟨eager .keep _ _, rfl, rfl⟩
  | ask g y n hy hn =>
    have h := branch (.branch (y.code tail) (n.code tail)) g x r z
    rw [code, h.1, h.2.1, h.2.2]
    simp only [Flow.execute, tests, Flow.Log.turn, read]
    cases get r g
    · exact ⟨hn.1, congrArg (false :: ·) hn.2.1, congrArg (g :: ·) hn.2.2⟩
    · exact ⟨hy.1, congrArg (true :: ·) hy.2.1, congrArg (g :: ·) hy.2.2⟩

end Choice
end SquareKit.NativeBit.Semantics.Feeds.Guards
