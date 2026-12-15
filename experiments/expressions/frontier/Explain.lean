import Frontier
open Lean AuthorSource SquareKit.Internal GraphArtifactEquality

namespace Frontier
inductive Failure where
  | missingBase | missingLive | wrongKey | invalidDeclaration | different
  | axiomRecord | opaqueRecord | quotientRecord | omitted (name : Name)
  deriving DecidableEq

def unsupported (n : Name) (a : ConstantInfo) : Failure :=
  if n ≠ a.name then .wrongKey else
    match a with
    | .axiomInfo _ => .axiomRecord
    | .opaqueInfo _ => .opaqueRecord
    | .quotInfo _ => .quotientRecord
    | _ => .invalidDeclaration

def diagnose (base live : Snapshot) (ns : List Name) (n : Name) : Option Failure :=
  match base n, live n with
  | none, _ => some .missingBase
  | _, none => some .missingLive
  | some a, some b =>
    match edges n a with
    | none => some (unsupported n a)
    | some es => if constantEq a b then
        (es.find? (fun e => decide (e ∉ ns))).map Failure.omitted
      else some .different

theorem diagnosis (base live : Snapshot) (ns : List Name) (n : Name) :
    diagnose base live ns n = none ↔ agrees base live ns n = true := by
  unfold diagnose agrees
  cases base n <;> cases live n <;> try simp
  rename_i a b
  cases edges n a <;> simp
  cases constantEq a b <;> simp [List.find?_eq_none]

/-- Inspect keys in proposal order, reporting the first failure. -/
def first (base live : Snapshot) (ns : List Name) :
    List Name → Option (Name × Failure)
  | [] => none
  | n :: rest =>
    match diagnose base live ns n with
    | some d => some (n,d)
    | none => first base live ns rest

theorem first_iff (base live : Snapshot) (ns xs : List Name) :
    first base live ns xs = none ↔ xs.all (agrees base live ns) = true := by
  induction xs with
  | nil => exact iff_of_true rfl rfl
  | cons x xs ih =>
    rw [first, List.all_cons, Bool.and_eq_true, ← diagnosis, ← ih]
    cases diagnose base live ns x <;> simp

theorem verify_iff {base live : Snapshot} {roots ends nodes : List Name} :
    verify base live roots ends nodes = true ↔
      (∀ n ∈ roots, n ∈ nodes) ∧ first base live (nodes ++ ends) nodes = none := by
  rw [verify, Bool.and_eq_true, first_iff]
  simp only [List.all_eq_true, decide_eq_true_eq]

/-- Derive rejection from a saved mismatch without reducing a second
copy of the concrete scan. -/
theorem reject_of_first {base live : Snapshot} {nodes : List Name} {err : Name × Failure}
    (roots : List Name) (h : first base live nodes nodes = some err) :
    verify base live roots [] nodes = false := by
  apply Bool.eq_false_iff.mpr
  intro success
  have ok := (verify_iff.mp success).2
  rw [List.append_nil, h] at ok
  contradiction

end Frontier
