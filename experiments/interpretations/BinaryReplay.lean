import Examples.ScriptReplay
import PreparedProofs
import TurnEvidence

/-! Compare the actual file theories to both original axioms at each stage.
Reindex the old Boolean labels by the two explicit file positions. -/
namespace BinaryReplay
open SquareKit.FiniteTheory FirstOrderCompiler Equation Script
open TurnTrial (A B C job)
open LawTrial

def source : Axioms A :=
  [⟨"undo", .letE (turn x v) useAgain, x⟩, ⟨"origin", .letE start useTwice, start⟩]

def middle : Axioms B := [⟨"back", mix v (mix v x), x⟩, ⟨"base", mix seed seed, seed⟩]

def final : Axioms C :=
  [⟨"recover", x, shifted v (shifted v x)⟩, ⟨"fixed", point, shifted point point⟩]

example : theory source ⟨0, by decide⟩ = LawTrial.source false ∧ theory source ⟨1, by decide⟩ = LawTrial.source true :=
  ⟨rfl, rfl⟩

example : theory middle ⟨0, by decide⟩ = LawTrial.middle false ∧ theory middle ⟨1, by decide⟩ = LawTrial.middle true :=
  ⟨rfl, rfl⟩

example : theory final ⟨0, by decide⟩ = finalLaws false ∧ theory final ⟨1, by decide⟩ = finalLaws true :=
  ⟨rfl, rfl⟩

variable {σ : Vocabulary}

def proves (a b : Axioms σ) : Except String (∀ k, Proof (theory a) (theory b k)) :=
  collect fun k => do
    let law := b.get k
    let d ← fetch (initial a) law.name
    let plan ← d.suggest law.lhs law.rhs 16
    d.align law.lhs law.rhs plan

def covers (a b : Axioms σ) := (proves a b).isOk && (proves b a).isOk

theorem entails {a b : Axioms σ} (h : (proves a b).isOk) :
    Nonempty (∀ k, Proof (theory a) (theory b k)) := by
  cases e : proves a b with
  | ok f => exact ⟨f⟩
  | error _ => rw [e] at h; contradiction

def matchesFile (rs : List Row) : Bool :=
  match Script.read job rs with
  | .error _ => false
  | .ok c =>
    match fetch c.source.proofs "goal" with
    | .error _ => false
    | .ok g => covers c.source.axioms source && covers c.middle.axioms middle &&
      covers c.target.axioms final && decide (code g.lhs = code goal.lhs) &&
      decide (code g.rhs = code goal.rhs)

def rs := PreparedProofs.data
def text := include_str "turn.proofs"

theorem read_text : rows text = rs := PreparedProofs.current text rfl

def Interderivable (a b : Axioms σ) :=
  Nonempty (∀ k, Proof (theory a) (theory b k)) ∧
  Nonempty (∀ k, Proof (theory b) (theory a k))

theorem reflects {a b : Axioms σ} (h : covers a b) : Interderivable a b :=
  ⟨entails (Bool.and_eq_true_iff.mp h).1, entails (Bool.and_eq_true_iff.mp h).2⟩

/-- Each list generates both original laws and conversely. The composite
source request also recovers the exact original term under substitution. -/
theorem comparison :
    ∃ c, Script.read job (rows text) = .ok c ∧
      Interderivable c.source.axioms source ∧ Interderivable c.middle.axioms middle ∧
      Interderivable c.target.axioms final ∧
      ∃ d, fetch c.source.proofs "goal" = .ok d ∧ equate d.lhs d.rhs = goal := by
  rw [read_text]
  have h : matchesFile rs = true := by decide +kernel
  unfold matchesFile at h
  cases e : Script.read job rs with
  | error _ => rw [e] at h; contradiction
  | ok c =>
    simp only [e] at h
    cases f : fetch c.source.proofs "goal" with
    | error _ => simp only [f] at h; contradiction
    | ok d =>
      simp only [f] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨a, b⟩, g⟩, l⟩, r⟩ := h
      refine ⟨c, rfl, reflects a, reflects b, reflects g, d, f, ?_⟩
      rw [injective _ _ l, injective _ _ r]
      rfl

end BinaryReplay
