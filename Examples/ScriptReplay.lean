import Examples.EquationScript

/-! Separate verification of a selected proof from refutation in a named final model. -/

namespace SquareKit.FiniteTheory.Script
open FirstOrderCompiler

structure Request where
  job : Translation.Job
  chain : Chain job
  source : Done chain.source.axioms
  model : Model job.n

def resolve (maps script : List Row) (name model : String) : Except String Request := do
  let j ← Translation.read maps
  let c ← read j script
  let d ← fetch c.source.proofs name
  return ⟨j,c,d, ← fetch j.models model⟩

structure Summary where
  lhs : String
  rhs : String
  source : List String
  middle : List String
  target : List String
  deriving Repr, DecidableEq

namespace Request
variable (r : Request)

abbrev finalLaws := r.chain.target.axioms

def Satisfies (m : Model r.job.n) : Prop :=
  ∀ k, Equation.Holds (meaning m) (theory r.finalLaws k)

def test : Bool :=
  decide (∀ (k : Key r.finalLaws) (x v : Value r.job.n),
    @Eq (Value r.job.n) (eval (meaning r.model) (r.finalLaws.get k).lhs (((),x),v))
      (eval (meaning r.model) (r.finalLaws.get k).rhs (((),x),v)))

theorem test_iff : r.test = true ↔ r.Satisfies r.model := by
  unfold test
  rw [decide_eq_true_iff]
  constructor
  · rintro h k ⟨⟨⟨⟩,x⟩,v⟩
    exact h k x v
  · exact fun h k x v => h k (((),x),v)

structure Transfer where
  first : MapProof r.chain.source.axioms r.chain.middle.axioms r.job.first
  second : MapProof r.chain.middle.axioms r.finalLaws r.job.second

def transfer : Except String r.Transfer := do
  let f ← certifyAll r.chain.source.axioms r.chain.middle r.job.first r.chain.first
  let g ← certifyAll r.chain.middle.axioms r.chain.target r.job.second r.chain.second
  return ⟨f,g⟩

def translated (u : Program r.job.source) :=
  Interpretation.translate (Interpretation.compose r.job.first r.job.second) u

def Agrees (m : Model r.job.n) : Prop :=
  ∀ x v, run m (r.translated r.source.lhs) x v = run m (r.translated r.source.rhs) x v

def goal := Equation.equate (r.translated r.source.lhs) (r.translated r.source.rhs)

variable {r} (t : Transfer r)

def Transfer.middle := r.source.via r.job.first t.first
def Transfer.target := t.middle.via r.job.second t.second

def Transfer.describe : Summary :=
  ⟨Translation.display r.source.lhs, Translation.display r.source.rhs,
    r.source.uses,t.middle.uses,t.target.uses⟩

def Transfer.derived : Equation.Proof (theory r.finalLaws) r.goal := by
  unfold goal translated
  rw [Interpretation.translate_compose, Interpretation.translate_compose]
  exact t.target.proof

include t in
theorem Transfer.sound (m : Model r.job.n) (h : r.Satisfies m) : r.Agrees m :=
  LawFile.compiled m h t.derived

end Request

inductive Claim where
  | proved (summary : Summary)
  | counter (x v l r : Nat)

namespace Request
variable (r : Request)

def trial : LawFile.Trial := ⟨r.job,⟨"request",r.source.lhs,r.source.rhs⟩,r.model⟩

def accepts : Claim → Bool
  | .proved s => match r.transfer with
    | .error _ => false
    | .ok t => decide (t.describe = s)
  | .counter a b l u => decide (r.trial.Witness a b l u)

def Derivable := Nonempty (Equation.Proof (theory r.finalLaws) r.goal)

def Guarantee : Claim → Prop
  | .proved s => (∃ t, r.transfer = .ok t ∧ t.describe = s) ∧
      r.Derivable ∧ ∀ m, r.Satisfies m → r.Agrees m
  | .counter a b l u => r.trial.Witness a b l u ∧ ¬ r.Derivable

theorem sound (h : r.Satisfies r.model) (c : Claim) (e : r.accepts c = true) :
    r.Guarantee c := by
  cases c with
  | proved s =>
    simp only [accepts] at e
    split at e
    · contradiction
    · rename_i t ht
      exact ⟨⟨t,ht,of_decide_eq_true e⟩,⟨t.derived⟩,t.sound⟩
  | counter a b l u =>
    have w : r.trial.Witness a b l u := of_decide_eq_true e
    refine ⟨w, ?_⟩
    rintro ⟨d⟩
    obtain ⟨x,v,_,_,left,right,ne⟩ := w
    have eq : r.trial.answer r.trial.law.lhs x v = r.trial.answer r.trial.law.rhs x v := by
      rw [← LawFile.Trial.compiled_answer, ← LawFile.Trial.compiled_answer]
      exact LawFile.compiled r.model h d x v
    exact ne (left.symm.trans ((congrArg Fin.val eq).trans right))

end Request

def accepts (ms rs : List Row) (label model : String) (c : Claim) : Bool :=
  match resolve ms rs label model with
  | .error _ => false
  | .ok r => r.test && r.accepts c

/-- Check shorter pieces without changing the tokenization of the full text. -/
theorem rows_join (a b : String) : rows (a ++ "\n" ++ b) = rows a ++ rows b := by
  unfold rows
  rw [String.toList_append, String.toList_append, List.append_assoc]
  change List.filter _ (List.map _ ((a.toList ++ '\n' :: b.toList).splitOn '\n')) = _
  rw [List.splitOn_append_cons_self, List.map_append, List.filter_append]

def join : List String → String
  | [] => ""
  | [s] => s
  | s :: t :: ss => s ++ "\n" ++ join (t :: ss)

theorem read_lines (ss : List String) : rows (join ss) = ss.flatMap rows := by
  match ss with
  | [] => rfl
  | [s] => simp [join]
  | s :: t :: ss => rw [join, rows_join, read_lines]; rfl

theorem from_lines {src : String} {rs : List Row} (ss : List String)
    (h : join ss = src) (e : ss.flatMap rows = rs) : rows src = rs := by
  rw [← h, read_lines,e]

structure Verified (maps script : String) (ms rs : List Row) (label model : String)
    (c : Claim) : Prop where
  source : rows maps = ms
  proofs : rows script = rs
  guarantee : match resolve (rows maps) (rows script) label model with
    | .error _ => False
    | .ok r => r.Satisfies r.model ∧ r.Guarantee c

theorem verify {maps script : String} {ms rs : List Row} {label model : String} {c : Claim}
    (hm : rows maps = ms) (hr : rows script = rs)
    (h : accepts ms rs label model c = true) : Verified maps script ms rs label model c := by
  refine ⟨hm, hr, ?_⟩
  rw [hm, hr]
  unfold accepts at h
  revert h
  cases resolve ms rs label model with
  | error => exact fun e => False.elim (Bool.false_ne_true e)
  | ok r =>
    intro e
    obtain ⟨test,ok⟩ := Bool.and_eq_true_iff.mp e
    have sat := r.test_iff.mp test
    exact ⟨sat,r.sound sat c ok⟩

end SquareKit.FiniteTheory.Script
