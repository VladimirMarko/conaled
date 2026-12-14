import Examples.NativeBitCases

/-! Recover an old equation through an assignment of a branch to a new
slot. The older payload must survive under a same-typed binder. -/
namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics FlagPacket

def delta := single.ctx.map inc
def key := inc.act (single.atBase root.step.raw)
def arg := inc.act one.raw
def expr := inc.act one.layer.raw
def replacement := branch key (literal true) arg (leaf key false)
abbrev At (a : Raw projectionSignature IndependentPacket.Slots) :=
  Proof source (term delta a (fiber source key))
abbrev Law (a b : Raw projectionSignature IndependentPacket.Slots) :=
  Proof source (termEq delta a b (fiber source key))

def wf : Proof source (ctx delta) := retain source single.wf

def keyTyped : Proof source (term delta key (indexTy source)) := by
  rw [← include_index]
  exact retain source (single.typed root.step)

def argTyped : At arg := by
  unfold At key
  rw [← include_fiber]
  exact retain source one.typed

def exprLaw : Law expr arg := by
  unfold Law key
  rw [← include_fiber]
  exact retain source one.secondLaw

def both : At replacement :=
  branchTyped wf keyTyped (literalTyped wf true) argTyped (leafTyped wf keyTyped false)

def step : Law replacement arg := compute wf keyTyped argTyped (leafTyped wf keyTyped false) true

def assign : More IndependentPacket.Slots → Raw projectionSignature IndependentPacket.Slots :=
  insert replacement Expr.var

def typedAssign : Env source (delta.extend (fiber source key)) delta assign :=
  TypedSubstitution.single (core source) _ _ _ wf both

def discharged : Law expr arg := by
  have h := TypedSubstitution.weaken (core source) delta (fiber source key)
    (.termEq expr arg (fiber source key)) wf (fiberTyped wf keyTyped) exprLaw
  have p := specialize h typedAssign
  change Proof source (termEq delta (Expr.subst assign (older expr))
    (Expr.subst assign (older arg)) (Expr.subst assign (older (fiber source key)))) at p
  have old : assign ∘ Sum.inr = Expr.var := rfl
  simp only [older, Expr.subst_rename, old, Expr.subst_id] at p
  exact p

def viaBranch : Law expr arg := by
  have rev : Law arg replacement := TypedSubstitution.rule (core source)
    (.termSymm _ _ _ _) (Fin.cases step fun i => Fin.elim0 i)
  have middle : Law expr replacement := TypedSubstitution.rule (core source)
    (.termTrans _ _ _ _ _) (Fin.cases discharged (Fin.cases rev fun i => Fin.elim0 i))
  exact TypedSubstitution.rule (core source) (.termTrans _ _ _ _ _)
    (Fin.cases middle (Fin.cases step fun i => Fin.elim0 i))

def oldProof : Old original.claim := by
  apply original.recover
  have p := viaBranch
  unfold Law key at p
  rw [← include_fiber] at p
  exact p

example : Expr.subst assign (older arg) = arg := rfl
example : Expr.subst assign recent = replacement := rfl
example : Expr.subst assign (older arg) ≠ Expr.subst assign recent := by
  intro e
  change Expr.var _ = Expr.app _ _ at e
  contradiction

end SquareKit.NativeBit.Reflection.OpenInput
