import Examples.GuardMachine
import Examples.GuardCriterion

namespace SquareKit.NativeBit.Semantics.Feeds.Guards
open FlagPacket FirstOrderCompiler StackMachine

def select (active : Domain) (g b : Bool) : Domain :=
  fun r => active r && decide (get r g = b)

def possible (active : Domain) (g b : Bool) : Bool :=
  points.any (select active g b)

theorem possible_of (active : Domain) (g : Bool) (r : Input) (h : active r) :
    possible active g (get r g) = true :=
  List.any_eq_true.mpr ⟨r, covers r, by simp [select, h]⟩

namespace Choice

def combine (g : Bool) (y n : Choice) := if y = n then y else ask g y n

theorem combines (r : Input) (g : Bool) (y n : Choice) :
    ((combine g y n).read r).keep = (if get r g then y.read r else n.read r).keep := by
  unfold combine
  split
  · subst n; simp
  · rfl

/-- Retain correlations by filtering the domain at each test. -/
def prune (active : Domain) : Choice → Choice
  | .leaf b => .leaf b
  | .ask g y n =>
    let l := y.prune (select active g true)
    let r := n.prune (select active g false)
    if !possible active g true then r else if !possible active g false then l else combine g l r

theorem prune_result (p : Choice) (active : Domain) (r : Input) (h : active r) :
    ((p.prune active).read r).keep = (p.read r).keep := by
  induction p generalizing active with
  | leaf => rfl
  | ask g y n hy hn =>
    have k := possible_of active g r h
    cases e : get r g
    · rw [e] at k
      have ih := hn (select active g false) (by simp [select, h, e])
      by_cases t : possible active g true <;> simp [prune, read, k, t, combines, e, ih, Record.push]
    · rw [e] at k
      have ih := hy (select active g true) (by simp [select, h, e])
      by_cases t : possible active g false <;> simp [prune, read, k, t, combines, e, ih, Record.push]

variable {tail : List Ty}

theorem optimized (p : Choice) (active : Domain) (x : Nat) (r : Input) (z : Stack Nat tail)
    (h : active r) : ((p.prune active).run x r z).1 = (p.run x r z).1 := by
  rw [(executed _ _ _ _).1, (executed p _ _ _).1, p.prune_result active r h]

/-- Read the Boolean result from the emitted payload, and both lists from the log. -/
def observed (p : Choice) (x : Nat) (z : Stack Nat tail) (r : Input) : Record :=
  let y := p.run x r z
  ⟨flagTest y.1.1.2, y.2.route, y.2.marks⟩

theorem observed_eq (p : Choice) (x : Nat) (z : Stack Nat tail) (r : Input) :
    p.observed x z r = p.read r := by
  obtain ⟨a, b, c⟩ := p.executed x r z
  simp only [observed, a, b, c]
  cases p.read r with
  | mk k _ _ => cases k <;> simp [flagTest, result, pick, value]

theorem exact_test {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : Choice) (view : Record → A) (active : Domain) (obs : Input → B)
    (x : Nat) (z : Stack Nat tail) :
    reuse active obs (conflict (fun r => view (p.read r))) = true ↔
      Enough active (view ∘ p.observed x z) obs := by
  rw [reuse_iff]
  simp only [Enough, Function.comp_apply, observed_eq]

/-- On one fixed tree the route already determines the full record.
Thus the same conflict table works for both clients. -/
theorem route_conflict (p : Choice) :
    conflict (fun r => (p.read r).route) = conflict (fun r => p.read r) := by
  unfold conflict
  dsimp only
  apply List.filter_congr
  rintro ⟨x, y⟩ _
  simp only [Applications.Memoization.Representation.lookup_tabulate]
  have eq : (p.read x).route = (p.read y).route ↔ p.read x = p.read y :=
    ⟨p.route_determines x y, congrArg Record.route⟩
  simp [Ne, eq]

end Choice
end SquareKit.NativeBit.Semantics.Feeds.Guards
