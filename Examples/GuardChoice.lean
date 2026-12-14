import Examples.NativeBitControl

namespace SquareKit.NativeBit.Semantics.Feeds.Guards
open FlagPacket FirstOrderCompiler StackMachine

/-- False names the original bit and true names the fresh bit. -/
abbrev Input := Bool × Bool
def get (r : Input) (g : Bool) := if g then r.2 else r.1

inductive Choice where
  | leaf (keep : Bool)
  | ask (guard : Bool) (yes no : Choice)
  deriving DecidableEq, Repr

structure Record where
  keep : Bool
  route : List Bool
  guards : List Bool
  deriving DecidableEq, Repr

def Record.push (g b : Bool) (r : Record) : Record :=
  ⟨r.keep, b :: r.route, g :: r.guards⟩

def Record.rename (f : Bool → Bool) (r : Record) : Record :=
  { r with guards := r.guards.map f }

def pull (f : Bool → Bool) (r : Input) : Input := (get r (f false), get r (f true))

theorem get_pull (f : Bool → Bool) (r : Input) (g : Bool) :
    get (pull f r) g = get r (f g) := by cases g <;> rfl

namespace Choice

def read (r : Input) : Choice → Record
  | .leaf k => ⟨k, [], []⟩
  | .ask g y n => (if get r g then y.read r else n.read r).push g (get r g)

def rename (f : Bool → Bool) : Choice → Choice
  | .leaf k => .leaf k
  | .ask g y n => .ask (f g) (y.rename f) (n.rename f)

theorem read_rename (p : Choice) (f : Bool → Bool) (r : Input) :
    (p.rename f).read r = (p.read (pull f r)).rename f := by
  induction p with
  | leaf => rfl
  | ask g y n hy hn =>
    simp only [rename, read, get_pull, hy, hn]
    cases get r (f g) <;> rfl

/-- With a fixed tree, decisions locate the actual reads. -/
theorem route_determines (p : Choice) (r s : Input)
    (e : (p.read r).route = (p.read s).route) : p.read r = p.read s := by
  induction p with
  | leaf => rfl
  | ask g y n hy hn =>
    simp only [read, Record.push, List.cons.injEq] at e
    simp only [read, e.1]
    rw [e.1] at e
    cases h : get s g <;> simp [h] at e ⊢
    · rw [hn e]
    · rw [hy e]

end Choice
end SquareKit.NativeBit.Semantics.Feeds.Guards
