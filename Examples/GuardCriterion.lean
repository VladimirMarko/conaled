import Applications.Memoization.Representation
import Examples.GuardChoice

namespace SquareKit.NativeBit.Semantics.Feeds.Guards
open FlagPacket FirstOrderCompiler StackMachine

abbrev Domain := Input → Bool
abbrev Edge := Input × Input

def points : List Input := [(false, false), (false, true), (true, false), (true, true)]

theorem covers (r : Input) : r ∈ points := by
  rcases r with ⟨a, b⟩
  cases a <;> cases b <;> decide

def pairs : List Edge :=
  let a := (false, false)
  let b := (false, true)
  let c := (true, false)
  let d := (true, true)
  [(a, b), (a, c), (a, d), (b, c), (b, d), (c, d)]

theorem covers_pair (x y : Input) : x = y ∨ (x, y) ∈ pairs ∨ (y, x) ∈ pairs := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

variable {A B : Type} (active : Domain) (goal : Input → A) (obs : Input → B)

def Enough : Prop :=
  ∀ r s, active r → active s → obs r = obs s → goal r = goal s

theorem enough_iff :
    Enough active goal obs ↔
    Function.FactorsThrough (fun x : {r // active r} => goal x) (fun x => obs x.val) := by
  constructor
  · exact fun h x y e => h _ _ x.property y.property e
  · exact fun h r s a b e => h (a := ⟨r, a⟩) (b := ⟨s, b⟩) e

variable [DecidableEq A] [DecidableEq B]

def direct := points.all fun x => points.all fun y =>
  !(active x && active y && decide (obs x = obs y)) || decide (goal x = goal y)

theorem direct_iff : direct active goal obs = true ↔ Enough active goal obs := by
  simp [direct, List.all_eq_true, covers, Enough, or_iff_not_imp_left]

open Applications.Memoization

def bitTable : Representation Input := .prod .bool .bool

example (f : Input → A) : bitTable.tabulate f =
    ((f (false, false), f (false, true)), (f (true, false), f (true, true))) := rfl

/-- Compile the goal independently of both the restriction and observation. -/
def conflict : List Edge :=
  let t := bitTable.tabulate goal
  pairs.filter fun e => decide (bitTable.lookup t e.1 ≠ bitTable.lookup t e.2)

theorem conflict_iff (x y : Input) :
    (x, y) ∈ conflict goal ↔ (x, y) ∈ pairs ∧ goal x ≠ goal y := by
  simp [conflict]

def reuse (es : List Edge) : Bool :=
  es.all fun e => !(active e.1 && active e.2 && decide (obs e.1 = obs e.2))

theorem reuse_iff : reuse active obs (conflict goal) = true ↔ Enough active goal obs := by
  simp only [reuse, List.all_eq_true, Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, and_imp,
    decide_eq_false_iff_not]
  constructor
  · intro h x y hx hy e
    by_contra ne
    rcases covers_pair x y with rfl | p | p
    · exact ne rfl
    · exact h _ ((conflict_iff goal x y).mpr ⟨p, ne⟩) hx hy e
    · exact h _ ((conflict_iff goal y x).mpr ⟨p, Ne.symm ne⟩) hy hx e.symm
  · rintro h ⟨x, y⟩ p hx hy e
    exact ((conflict_iff goal x y).mp p).2 (h _ _ hx hy e)

end SquareKit.NativeBit.Semantics.Feeds.Guards
