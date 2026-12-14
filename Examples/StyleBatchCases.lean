import Examples.StyleBatchWork
import Examples.StylePublicationCases
import SquareKit.DiscreteScales

namespace StyleRepair.Publication.Shared

open Durability Durability.Publication

def answer (p : Program) (w : Packet) :=
  (deliver [] (request p) w .complete).1

def shadowed := repeated [('x', false), ('x', true)] 2
def wrongSecond : Packet :=
  { pack shadowed with rows := [(.named, some (.fixed false)), (.named, some (.fixed true))] }

example : answer shadowed wrongSecond = .refused .content ∧
    answer shadowed { wrongSecond with rows := wrongSecond.rows.tail } = .refused .metadata ∧
    answer shadowed { wrongSecond with rows := wrongSecond.rows ++ wrongSecond.rows } =
      .refused .metadata := by decide

def noBinding := repeated [('z', false)] 2

example : answer noBinding (pack noBinding) = .submitted .published ∧
    answer noBinding { pack noBinding with rows := [(.named, none), (.named, some .current)] } =
      .refused .content := by decide

-- A stale last binding leaves the first match untouched.
def stale : Scope := ('x', true) :: (List.replicate 62 ('z', false) ++ [('z', true)])

example : (search early).1 = (search stale).1 ∧
    owner (repeated early 1) (pack (repeated stale 1)) = (64, 0) ∧
    answer (repeated early 1) (pack (repeated stale 1)) = .refused .metadata := by decide

-- Unused headers impose no condition. Full input still matters for retries.
example :
    let w := { pack literal with scope := late, theme := (true, false) }
    let log := (deliver [] (request literal) w .complete).2
    owner literal w = (0, 0) ∧ answer literal w = .submitted .published ∧
    (deliver log (request { literal with scope := [] }) w .complete).1 =
      .submitted .conflict := by decide

example : answer expanded (pack imported) = .refused .metadata ∧
    answer { lines := [] } ⟨late, (false,false), []⟩ = .submitted .published := by decide

-- Two equal resolved values with different keys exchange positions.
example :
    let p := { named with lines := named.lines ++ literal.lines }
    let w := pack p
    w.rows.map Prod.snd = w.rows.reverse.map Prod.snd ∧
    answer p { w with rows := w.rows.reverse } = .refused .metadata := by decide

-- Even identical lowered blocks can conceal different resolution results.
example :
    let w : Packet := { pack literal with rows := [(.blue, some (.branch true true))] }
    (expand w).map (emit ∘ Prod.snd) = compile literal ∧
    answer literal w = .refused .content := by decide

example :
    let p : Program := { lines := [⟨.stamp, []⟩] }
    let w : Packet := { pack p with rows := [(.stamp, some (.branch false true))] }
    let code := (expand w).map (emit ∘ Prod.snd)
    (∀ service style, execute service style code = execute service style (compile p)) ∧
    code ≠ compile p ∧ answer p w = .refused .content := by
  refine ⟨fun _ style => ?_, by decide, by decide⟩
  cases style <;> rfl

def packet := pack expanded

example : deliver [] first packet .complete = (.submitted .published, committed) :=
  honest [] first .complete

example : deliver (deliver [] first packet .beforeCommit).2 first packet .complete =
    (.submitted .published, committed) ∧
    deliver (deliver [] first packet .beforeAck).2 first packet .complete =
      (.submitted .replayed, committed) ∧
    deliver committed first { packet with rows := [] } .complete =
      (.refused .metadata, committed) := ⟨rfl, rfl, rfl⟩

example : deliver committed (request shifted) packet .complete = (.submitted .conflict, committed) ∧
    deliver committed again packet .complete = (.submitted .published, two) ∧
    replay (deliver committed again packet .complete).2 again.key =
      some (compile shifted, [(7, .oldSpelling)]) := ⟨rfl, rfl, rfl⟩

example : report expanded (build expanded (restore (saved first).payload)).blocks =
      report expanded (compile expanded) :=
  (checked_report first packet _ (checker.accepted first packet (pack_eq _))).2

example :
    let log := (deliver [] (request relink) packet .complete).2
    replay log (request relink).key = some (report relink (compile relink)) ∧
    offline false (compile relink) = none ∧
    execute false false (compile relink) ≠ direct relink false := by decide

end StyleRepair.Publication.Shared

namespace Durability.Publication

/-- An independent specialization checks square-root brackets without
calling square root in either decision. -/
def roots : Batch (id : List Nat → List Nat) Nat.sqrt (List (Nat × Nat)) where
  expand := id
  metadata ks rows := decide (rows.map Prod.fst = ks)
  content rows := rows.all fun (n, a) => decide (a * a ≤ n ∧ n < (a+1) * (a+1))
  metadata_iff _ _ := by simp
  content_iff rows := by simp [List.all_eq_true, Nat.eq_sqrt]

example (k : Nat) :
    let q : Record (List Nat) := ⟨0, 1, [2 ^ (2*k)]⟩
    roots.check q [(2 ^ (2*k), 2 ^ k)] = .ok (localResult id Nat.sqrt q) := by
  intro q
  apply roots.accepted
  simp [roots, produce, q, SquareKit.DiscreteScales.sqrt_two_pow_even]

example : roots.check ⟨0, 1, [8,9]⟩ [(8,2),(9,2)] = .error .content := by decide

end Durability.Publication
