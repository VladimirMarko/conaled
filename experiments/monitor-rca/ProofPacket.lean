import ProofDecode

/-! A separate target and a shared induction context travel with the proof. -/
namespace ReverseMath.Monitor.Restricted.File
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

def Goal.put : Goal → Bytes → Bytes
  | .inductionOf false, xs => 30 :: xs
  | .inductionOf true, xs => 31 :: xs
  | .members, xs => 32 :: xs
  | .both p q, xs => 33 :: p.put (q.put xs)

theorem target_unique (p q : Goal) (s t : Bytes) (h : p.put s = q.put t) :
    p = q ∧ s = t := by
  induction p generalizing s t q with
  | inductionOf b =>
    cases q with
    | inductionOf c => cases b <;> cases c <;> simp_all [Goal.put]
    | members | both => cases b <;> simp [Goal.put] at h
  | members =>
    cases q with
    | inductionOf c => cases c <;> simp [Goal.put] at h
    | members => exact ⟨rfl, (List.cons.inj h).2⟩
    | both => cases h
  | both a b ih jh =>
    cases q with
    | inductionOf c => cases c <;> simp [Goal.put] at h
    | members => cases h
    | both x y =>
      obtain ⟨rfl, e⟩ := ih x (b.put s) (y.put t) (List.cons.inj h).2
      obtain ⟨rfl, rfl⟩ := jh y s t e
      exact ⟨rfl, rfl⟩

structure Report where
  matrixAnd : Bool
  plan : Plan
  deriving DecidableEq, Repr

namespace Report

def goal (r : Report) := r.plan.target r.matrixAnd

def proof (r : Report) : Checked r.goal.sentence := r.plan.proof r.matrixAnd

def payload (r : Report) := r.plan.emit r.matrixAnd (13 :: r.goal.put [])

def encode (r : Report) : Bytes := 82 :: 1 :: 1 :: 1 :: flag r.matrixAnd :: r.payload

end Report

def header : Bytes → Except Fault (Bool × Bytes)
  | 82 :: 1 :: 1 :: 1 :: 0 :: xs => .ok (false, xs)
  | 82 :: 1 :: 1 :: 1 :: 1 :: xs => .ok (true, xs)
  | 82 :: 1 :: _ :: _ :: _ :: _ => .error .badScheme
  | 82 :: 1 :: _ => .error .truncated
  | _ => .error .unsupported

def parse (xs : Bytes) : Except Fault Report :=
  match header xs with
  | .error e => .error e
  | .ok (b, body) =>
    match scan b body.length body [] with
    | .error e => .error e
    | .ok (p, suffix) =>
      if suffix = (p.target b).put [] then .ok ⟨b, p⟩ else .error .wrongTarget

theorem scan_payload (r : Report) :
    scan r.matrixAnd r.payload.length r.payload [] = .ok (r.plan, r.goal.put []) := by
  have h := emit_length r.matrixAnd r.plan (13 :: r.goal.put [])
  change r.plan.nodes + ((r.goal.put []).length + 1) ≤ r.payload.length at h
  obtain ⟨n, e⟩ : ∃ n, r.payload.length = r.plan.nodes + (n + 1) :=
    ⟨r.payload.length - r.plan.nodes - 1, by omega⟩
  rw [e, Report.payload, scan_emit]
  rfl

theorem parse_encode (r : Report) : parse r.encode = .ok r := by
  have h : header r.encode = .ok (r.matrixAnd, r.payload) := by
    cases r with | mk b p => cases b <;> rfl
  simp only [parse, h, scan_payload, Report.goal, ite_true]

end ReverseMath.Monitor.Restricted.File
