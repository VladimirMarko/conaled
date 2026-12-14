import Examples.NativeBitSections

/-! Evaluate the open projection and compare with both packet machines. -/
namespace SquareKit.NativeBit.Semantics
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual FlagPacket

def packet : Family where
  Accepts k v := v < k + 2
  step m := m + 1
  other := NativeBitSetting.Declarations.packets.d
  next m := (NativeBitSetting.Declarations.packets.t m).val
  member m := (NativeBitSetting.Declarations.packets.t m).isLt

def pick (v : Bool) (k : Nat) := (value k v).val

theorem available : Sections packet pick := fun b k => (value k b).isLt

abbrev packetModel := expanded packet pick

def input (x : Nat) (b : Bool) : KY → D :=
  Contextual.Algebra.push (index x) (val (.bit b))

theorem fits (x : Nat) (b : Bool) : packetModel.Fits inputs (input x b) :=
  packetModel.extend (index_fits (withSections packet pick available) x)
    (show Has (val (.bit b)) bits from ⟨b, rfl⟩)

/-- Substituting the native policy gives a fitting environment for the
original projection, including its dependent second input. -/
theorem packet_assignment (x : Nat) (b : Bool) (p : Policy) :
    packetModel.Fits ((IndependentPacket.inputs successor).map (includeOld source))
      (packetModel.eval (input x b) ∘ args (older recent) recent p) :=
  packetModel.assignment (valid_rows packet pick available) (fun _ e => e.elim)
    (bodyEnv inputsWF openIndex openBit p) (fits x b)

theorem eval_key (x : Nat) (b : Bool) :
    packetModel.eval (input x b) (key (older recent)) = val (.number (x + 1)) := by
  unfold key packetModel
  rw [Algebra.subst]
  have e := unchanged packet pick
    ((expanded packet pick).eval (input x b) ∘ arg (older recent)) successor.expression
  refine e.trans ?_
  exact eval_s packet _ _

theorem eval_policy (x : Nat) (b : Bool) (p : Policy) :
    packetModel.eval (input x b) (policy (key (older recent)) recent p) =
      val (.number (pick (answer b p) (x + 1))) := by
  induction p with
  | keep | zero =>
    rw [policy, eval_leaf, eval_key]
    rfl
  | ifSet y n hy hn =>
    rw [policy, eval_branch, hy, hn]
    cases b <;> rfl

abbrev program (p : Policy) : Term KY := body (older recent) recent p

theorem result (x : Nat) (b : Bool) (p : Policy) :
    packetModel.eval (input x b) (program p) = val (.number (pick (answer b p) (x + 1))) := by
  have h := valid packet pick available (fun _ e => e.elim)
    (bodyBeta inputsWF openIndex openBit p) (input x b) (fits x b)
  exact h.2.trans (eval_policy x b p)

theorem typed (x : Nat) (b : Bool) (p : Policy) :
    Has (packetModel.eval (input x b) (program p))
      (packetModel.eval (input x b) (bodyType (older recent) recent p)) :=
  valid packet pick available (fun _ e => e.elim)
    (bodyTyped inputsWF openIndex openBit p) (input x b) (fits x b)

open FirstOrderCompiler

/-- The semantics predicts the index and value from the open expression.
Both executions preserve any stack suffix. -/
theorem agreement (x : Nat) (b : Bool) (p : Policy) {tail} (z : StackMachine.Stack Nat tail) :
    (readBody (translate.act (program p))).map (fun q =>
      StackMachine.run interpret (code q tail) ((((), x), bit b), z)) =
        some ((num (packetModel.eval (input x b) (key (older recent))),
          num (packetModel.eval (input x b) (program p))), z) ∧
    StackMachine.run LanguagePacket.denote (IndependentPacket.machine successor tail)
      ((((), x), num (packetModel.eval (input x b) (program p))), z) =
        ((x + 1, num (packetModel.eval (input x b) (program p))), z) := by
  rw [eval_key, result]
  constructor
  · exact execute_readback _ _ p x b z
  · exact IndependentPacket.execute _ _ _ _

theorem unused_input (x : Nat) (b : Bool) (p : Policy) :
    packetModel.eval (index x) (Expr.subst (dropBit (!b))
      (Expr.subst (Expr.lift (dropBit b)) (older (program p)))) =
        packetModel.eval (input x b) (program p) := by
  rw [subst_weak, Algebra.subst, older, Algebra.rename, Algebra.subst]
  congr 1
  funext v
  cases v with
  | inl i => fin_cases i; cases b <;> rfl
  | inr => rfl

theorem asymmetric (x : Nat) (b : Bool) :
    packetModel.eval (input x b) (program swapped) ≠ packetModel.eval (input x b) (program gate) := by
  rw [result, result]
  cases b <;> simp [pick, value, answer, swapped, gate, val]

theorem redundant (x : Nat) (b : Bool) :
    packetModel.eval (input x b) (program nested) = packetModel.eval (input x b) (program gate) ∧
    translate.act (program nested) ≠ translate.act (program gate) := by
  refine ⟨?_, distinct _ _ (by decide)⟩
  rw [result, result]
  cases b <;> rfl

end SquareKit.NativeBit.Semantics
