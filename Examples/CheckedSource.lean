import Examples.TheoryReplay
import Examples.RelationReplay

/-! Reuse materialized token rows or a resolved file for several named checks.
All conclusions are indexed by the original text. -/
namespace SquareKit.FiniteTheory
namespace FileEvidence
variable {n : Nat} {σ : Vocabulary} {src : String} {rs : List Row} {b : Book n σ}

theorem parsed (read : rows src = rs) (parsedRows : parseRows rs = .ok ⟨n, σ, b⟩) :
    parse src = .ok ⟨n, σ, b⟩ :=
  (congrArg parseRows read).trans parsedRows

def check (route program : String) : Except String (Σ n σ, Book n σ) → Bool
  | .error _ => false
  | .ok ⟨_, _, book⟩ =>
    match resolve book route program with
    | .error _ => false
    | .ok q => decide q.Requirements

theorem check_iff (route program : String) :
    check route program (parse src) = true ↔ Certified src route program := by
  have certified : Obligations src route program ↔ Certified src route program :=
    ⟨certify src route program, Certified.evidence⟩
  rw [← certified]
  unfold Obligations request
  cases parse src with
  | error => exact ⟨Bool.false_ne_true, False.elim⟩
  | ok p =>
    rcases p with ⟨n, σ, book⟩
    simp only [check, Except.bind, Bind.bind, Pure.pure, Except.pure]
    cases resolve book route program with
    | error => exact ⟨Bool.false_ne_true, False.elim⟩
    | ok q => exact decide_eq_true_iff

theorem of_rows (read : rows src = rs) (route program : String) :
    check route program (parseRows rs) = true ↔ Certified src route program := by
  rw [← read]
  exact check_iff (src := src) route program

theorem of_book (h : parse src = .ok ⟨n, σ, b⟩) (route program : String) :
    check route program (.ok ⟨n, σ, b⟩) = true ↔ Certified src route program := by
  rw [← h, check_iff]

theorem of_query (h : parse src = .ok ⟨n, σ, b⟩) {route program : String}
    {q : Query n σ} (e : resolve b route program = .ok q) :
    q.Requirements ↔ Certified src route program := by
  rw [← of_book h, check, e]
  exact decide_eq_true_iff.symm

end FileEvidence
end SquareKit.FiniteTheory

namespace SquareKit.FiniteTheory.Comparison

def checkRows (rs : List Row) (route program : String) (s : Sample) (c : Claim) : Bool :=
  match requestRows rs route program s with
  | .error _ => false
  | .ok q => decide (q.Checks c)

theorem checkRows_iff {src : String} {rs : List Row} (read : rows src = rs)
    (route program : String) (s : Sample) (c : Claim) :
    checkRows rs route program s c = true ↔ Verified src route program s c := by
  have verified : Holds src route program s c ↔ Verified src route program s c :=
    ⟨verify _ _ _ _ _, Verified.checked⟩
  rw [← verified]
  unfold Holds request checkRows
  rw [read]
  cases requestRows rs route program s with
  | error => exact ⟨Bool.false_ne_true, False.elim⟩
  | ok q => exact decide_eq_true_iff

end SquareKit.FiniteTheory.Comparison
