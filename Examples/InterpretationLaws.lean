import Examples.InterpretationReplay
import SquareKit.FirstOrderEvidence

/-! One line names a law. Two ordinary open programs give its sides. -/
namespace SquareKit.FiniteTheory.LawFile
open FirstOrderCompiler Translation

structure Law (σ : Vocabulary) where
  name : String
  lhs : Program σ
  rhs : Program σ

def Law.equation (l : Law σ) := Equation.equate l.lhs l.rhs

def readOne (σ : Vocabulary) (rs : List Row) : Except String (Law σ × List Row) := do
  let ["law", name] :: rest := rs | throw "expected law"
  NamedChoices.checkName 2 name
  let (lhs, rest) ← readProgram σ rest
  let (rhs, rest) ← readProgram σ rest
  return (⟨name, lhs, rhs⟩, rest)

def read (σ : Vocabulary) (rs : List Row) : Except String (Law σ) := do
  let (law, []) ← readOne σ rs | throw "unexpected rows after right side"
  return law

structure Trial where
  j : Job
  law : Law j.source
  model : Model j.n

def resolve (maps laws : List Row) (label model : String) : Except String Trial := do
  let j ← Translation.read maps
  let law ← read j.source laws
  unless law.name = label do throw s!"unknown law {label}"
  return ⟨j, law, ← fetch j.models model⟩

namespace Trial

def Holds (s : Trial) : Prop :=
  Equation.Holds (Interpretation.pull s.j.first (Interpretation.pull s.j.second (meaning s.model)))
    s.law.equation

def answer (s : Trial) (t : Program s.j.source) (x v : Value s.j.n) : Value s.j.n :=
  eval (Interpretation.pull s.j.first (Interpretation.pull s.j.second (meaning s.model)))
    t (((),x),v)

theorem compiled_answer (s : Trial) (t : Program s.j.source) (x v : Value s.j.n) :
    run s.model (Interpretation.translate (Interpretation.compose s.j.first s.j.second) t) x v =
      s.answer t x v := by
  rw [run_eq, Interpretation.translate_compose, Interpretation.eval_translate,
    Interpretation.eval_translate]
  rfl

theorem holds_iff (s : Trial) :
    s.Holds ↔ ∀ x v, s.answer s.law.lhs x v = s.answer s.law.rhs x v := by
  constructor
  · exact fun h x v => h (((),x),v)
  · rintro h ⟨⟨⟨⟩,x⟩,v⟩
    exact h x v

end Trial

theorem compiled {σ : Vocabulary} {n : Nat} {I : Type} {A : I → Equation (Op σ)}
    {u w : Expr σ Inputs} (m : Model n)
    (h : ∀ k, Equation.Holds (meaning m) (A k))
    (d : Equation.Proof A (Equation.equate u w)) (x v : Value n) :
    run m u x v = run m w x v := by
  rw [run_eq, run_eq]
  exact Equation.sound (meaning m) h d (((),x),v)

inductive Claim where
  | valid
  | counter (x v left right : Nat)

abbrev Trial.Witness (s : Trial) (a b l r : Nat) : Prop :=
  ∃ x v : Value s.j.n, x.val = a ∧ v.val = b ∧
    (s.answer s.law.lhs x v).val = l ∧ (s.answer s.law.rhs x v).val = r ∧ l ≠ r

def accepts (ms ls : List Row) (label model : String) (c : Claim) : Bool :=
  match resolve ms ls label model with
  | .error _ => false
  | .ok s =>
    match c with
    | .valid => decide (∀ x v, s.answer s.law.lhs x v = s.answer s.law.rhs x v)
    | .counter a b l r => decide (s.Witness a b l r)

def Trial.Guarantee (s : Trial) : Claim → Prop
  | .valid => s.Holds
  | .counter a b l r => s.Witness a b l r ∧ ¬ s.Holds

structure Verified (maps laws : String) (ms ls : List Row) (label model : String)
    (c : Claim) : Prop where
  source : rows maps = ms
  law : rows laws = ls
  guarantee : match resolve (rows maps) (rows laws) label model with
    | .error _ => False
    | .ok s => s.Guarantee c

theorem verify {maps laws : String} {ms ls : List Row} {label model : String} {c : Claim}
    (hm : rows maps = ms) (hl : rows laws = ls)
    (h : accepts ms ls label model c = true) : Verified maps laws ms ls label model c := by
  refine ⟨hm, hl, ?_⟩
  rw [hm, hl]
  unfold accepts at h
  revert h
  cases resolve ms ls label model with
  | error => exact fun e => False.elim (Bool.false_ne_true e)
  | ok s =>
    cases c with
    | valid => exact fun e => s.holds_iff.mpr (of_decide_eq_true e)
    | counter a b l r =>
      intro e
      have w : s.Witness a b l r := of_decide_eq_true e
      refine ⟨w, ?_⟩
      intro valid
      obtain ⟨x,v,_,_,left,right,ne⟩ := w
      exact ne (left.symm.trans ((congrArg Fin.val (s.holds_iff.mp valid x v)).trans right))

end SquareKit.FiniteTheory.LawFile
