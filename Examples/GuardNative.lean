import Examples.GuardMachine

namespace SquareKit.NativeBit.Semantics.Feeds.Guards
open FlagPacket FirstOrderCompiler StackMachine
open DependentTheoryMaps DependentPairJudgments Judgment

namespace Choice

def raw : Choice → Semantics.Term Extra
  | .leaf b => NativeBit.leaf (shift 1) b
  | .ask g y n => NativeBit.branch (shift 1) (which g).raw y.raw n.raw

def typed (p : Choice) : Proof source (term scope p.raw (fiber source (shift 1))) := by
  match p with
  | .leaf b => exact leafTyped scopeWF (shiftTyped 1) b
  | .ask g y n => exact branchTyped scopeWF (shiftTyped 1) (which g).typed y.typed n.typed

def replace (f : Bool → Bool) : Extra → Semantics.Term Extra :=
  insert (which (f true)).raw (bind (shift 0) (which (f false)).raw)

def checked (f : Bool → Bool) : Env source scope scope (replace f) :=
  TypedSubstitution.extendSource (env scopeWF (shiftTyped 0) (which (f false)).typed)
    bitTy (which (f true)).raw (by rw [subst_bit]; exact (which (f true)).typed)

theorem renamed (p : Choice) (f : Bool → Bool) :
    Expr.subst (replace f) p.raw = (p.rename f).raw := by
  have k : Expr.subst (replace f) (shift 1) = shift 1 := by
    rw [shift, subst_key]
    rfl
  induction p with
  | leaf => simp [raw, rename, k]
  | ask g y n hy hn =>
    simp only [raw, rename, subst_branch, k, hy, hn]
    cases g <;> rfl

/-- Specialize the original typing derivation along the actual typed slot assignment. -/
def reindexed (p : Choice) (f : Bool → Bool) :
    Proof source (term scope (p.rename f).raw (fiber source (shift 1))) := by
  have h := specialize (A := source) p.typed (checked f)
  change Proof source (term scope (Expr.subst (replace f) p.raw)
    (Expr.subst (replace f) (fiber source (shift 1)))) at h
  rw [renamed, DependentPairDeclarations.Terms.subst_B, shift, subst_key] at h
  exact h

theorem meaning (p : Choice) (x : Nat) (r : Input) :
    packetModel.eval (assignment x r.1 r.2) p.raw = val (.number (result x (p.read r).keep).2) := by
  induction p with
  | leaf b =>
    rw [raw, eval_leaf, shifted]
    rfl
  | ask g y n hy hn =>
    have e : packetModel.eval (assignment x r.1 r.2) (which g).raw = val (.bit (get r g)) := by
      cases g <;> exact Switch.read _ _ _ _
    rw [raw, eval_branch, hy, hn, e, read]
    cases get r g <;> rfl

theorem realized {tail : List Ty} (p : Choice) (x : Nat) (r : Input) (z : Stack Nat tail) :
    packetModel.eval (assignment x r.1 r.2) p.raw = val (.number (p.run x r z).1.1.2) := by
  rw [p.meaning, (p.executed x r z).1]

end Choice
end SquareKit.NativeBit.Semantics.Feeds.Guards
