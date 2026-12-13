import Examples.ChoiceObligations

/-! An open choice program with a supplied argument in a varying fiber.
Only the declared input bound restricts that argument. -/
namespace SquareKit.NamedChoices
open FirstOrderCompiler FlagPacket GuardedChoices
open FirstOrderCompiler.Term (Sub)

structure Family where
  bound : Expr [.base]
  body : Program Args

def parseFamily : List String → Except String Family
  | "family" :: name :: "given" :: arg :: "below" :: bound :: rest => do
    checkName 2 name
    checkName 4 arg
    let env : Env [.base] := [(name, newest)]
    let k ← expression env 6 bound
    return ⟨k, ← parseBody (extend env arg) 7 rest⟩
  | _ => .error "expected family NAME given ARG below BOUND"

namespace Family

def size (p : Family) (n : Nat) := eval interpret p.bound ((), n)

def inspect (p : Family) (n v : Nat) :=
  (requirements p.body Sub.ident).inspect (((), n), v)

def execute (p : Family) (n v : Nat) := run machine p.body (((), n), v)

def input (p : Family) (n : Nat) (v : Fin (p.size n)) :
    Display.Point interpret (base.extend p.bound) :=
  ⟨(((), n), v.val), trivial, v.isLt⟩

theorem replay (p : Family) (n v : Nat) :
    (p.inspect n v).forget = p.execute n v :=
  inspect_machine _ _

theorem checked (p : Family) (n : Nat) (v : Fin (p.size n)) (a : Answer) :
    p.execute n v.val = .ok a ↔ Judgment (p.input n v) p.body a := by
  unfold execute
  rw [machine_eq]
  exact ⟨sound (p.input n v) p.body, Judgment.complete⟩

def Total (p : Family) (domain : Nat → Prop) : Prop :=
  ∀ n, domain n → ∀ v : Fin (p.size n), ∃ a, p.execute n v.val = .ok a

def Obligations (p : Family) (domain : Nat → Prop) : Prop :=
  ∀ n v, domain n → v < p.size n →
    (requirements p.body Sub.ident).Holds (((), n), v)

theorem total_iff (p : Family) (domain : Nat → Prop) :
    p.Total domain ↔ p.Obligations domain := by
  constructor
  · intro h n v hn hv
    exact (admitted_iff _ _).mpr (h n hn ⟨v, hv⟩)
  · intro h n hn v
    exact (admitted_iff _ _).mp (h n v hn v.isLt)

theorem Total.selection {p : Family} {domain : Nat → Prop} (h : p.Total domain)
    {n : Nat} (hn : domain n) (v : Fin (p.size n)) :
    ∃ a, p.execute n v.val = .ok a ∧ Judgment (p.input n v) p.body a := by
  obtain ⟨a, ha⟩ := h n hn v
  exact ⟨a, ha, (p.checked n v a).mp ha⟩

end Family

def Uniform (src : List String) (domain : Nat → Prop) : Prop :=
  match parseFamily src with
  | .error _ => False
  | .ok p => p.Total domain

def Conditions (src : List String) (domain : Nat → Prop) : Prop :=
  match parseFamily src with
  | .error _ => False
  | .ok p => p.Obligations domain

theorem uniform_iff (src : List String) (domain : Nat → Prop) :
    Uniform src domain ↔ Conditions src domain := by
  unfold Uniform Conditions
  cases parseFamily src with
  | error => rfl
  | ok p => exact p.total_iff _

/-- A counterexample has to pass the input guard. The trace pins the
first failure and all earlier successful choices. -/
def Counterexample (src : List String) (n v : Nat) (accepted : Slots)
    (pos : Nat) (name : Option String) (bound value : Nat) : Prop :=
  match parseFamily src with
  | .error _ => False
  | .ok p => v < p.size n ∧ p.inspect n v = .failed accepted pos name bound value

theorem reject_at (src : List String) (n v : Nat) (accepted : Slots)
    (pos : Nat) (name : Option String) (bound value : Nat)
    (bad : Counterexample src n v accepted pos name bound value) :
    ¬ Uniform src (fun _ => True) := by
  unfold Counterexample at bad
  revert bad
  unfold Uniform
  cases parseFamily src with
  | error => exact False.elim
  | ok p =>
    intro bad total
    obtain ⟨a, ha⟩ := total n trivial ⟨v, bad.1⟩
    change p.execute n v = .ok a at ha
    rw [← p.replay, bad.2] at ha
    cases name <;> contradiction

end SquareKit.NamedChoices
