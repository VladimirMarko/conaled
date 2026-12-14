import ProofStream

/-! A stack of completed branches. Each step consumes at least one byte. -/
namespace ReverseMath.Monitor.Restricted.File
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

def scan (b : Bool) : Nat → Bytes → List Plan → Except Fault (Plan × Bytes)
  | 0, _, _ => .error .truncated
  | _+1, 13 :: xs, [p] => .ok (p, xs)
  | _+1, 13 :: _, _ => .error .badStack
  | n+1, 10 :: a :: xs, s =>
    if a = flag b then scan b n xs (.identity :: s) else .error .badScheme
  | n+1, 11 :: x :: y :: l :: r :: w :: xs, s =>
    if h : x = y then .error .capture else
      match names x y l r with
      | some e => .error e
      | none =>
        match premises b x y w xs with
        | .error e => .error e
        | .ok (t, ys) => scan b n ys (.choose x y h t :: s)
  | n+1, 12 :: xs, r :: l :: s => scan b n xs (.join l r :: s)
  | _+1, 12 :: _, _ => .error .badStack
  | _+1, [], _ | _+1, 10 :: _, _ | _+1, 11 :: _, _ => .error .truncated
  | _+1, _, _ => .error .unsupported

def Plan.nodes : Plan → Nat
  | .identity | .choose .. => 1
  | .join l r => l.nodes + (r.nodes + 1)

theorem emit_length (b : Bool) (p : Plan) (xs : Bytes) :
    p.nodes + xs.length ≤ (p.emit b xs).length := by
  induction p generalizing xs with
  | identity => simp [Plan.nodes, Plan.emit]; omega
  | choose x y h t => cases t <;> simp [Plan.nodes, Plan.emit, branch] <;> omega
  | join l r ih jh =>
    have a := ih (r.emit b (12 :: xs))
    have d := jh (12 :: xs)
    simp only [Plan.nodes, Plan.emit, List.length_cons] at *
    omega

theorem scan_emit (b : Bool) (p : Plan) (n : Nat) (xs : Bytes) (s : List Plan) :
    scan b (p.nodes + n) (p.emit b xs) s = scan b n xs (p :: s) := by
  induction p generalizing n xs s with
  | identity => simp [Plan.emit, Plan.nodes, Nat.one_add, scan]
  | choose x y h t =>
    simp [Plan.emit, Plan.nodes, Nat.one_add, scan, h, names_ok _ _ h, premises_ok]
  | join l r ih jh =>
    rw [Plan.emit, Plan.nodes, Nat.add_assoc, Nat.add_assoc, ih, jh, Nat.one_add]
    rfl

end ReverseMath.Monitor.Restricted.File
