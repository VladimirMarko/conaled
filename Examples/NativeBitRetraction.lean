import Examples.NativeBitSeparation

/-! A raw retraction and an obstruction to any proof-preserving
retraction fixing the old syntax, already at a single choice row. -/
namespace SquareKit.NativeBit.Reflection
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics

/-- The default expression N suffices to erase new operations on raw syntax.
This sends even a bit literal to a type. -/
def forget : OperationMap (Ext source) projectionSignature where
  operation
    | .inl s, a => .app s a
    | .inr _, _ => N
  natural f sym a := by
    cases sym with
    | inl => rfl
    | inr => exact DependentPairDeclarations.Terms.subst_N _ _

abbrev back := SyntaxMap.ofOperations forget
abbrev inc := includeOld source

def Retraction (r : SyntaxMap (Ext source) projectionSignature) : Prop :=
  ∀ {V : Type} (e : PExpr V), r.act (inc.act e) = e

theorem retract : Retraction back := by
  intro V e
  induction e with
  | var => rfl
  | app sym args ih =>
    change Expr.app sym (fun i => back.act (inc.act (args i))) = _
    congr 1
    funext i
    exact ih i

theorem raw_injective : Function.Injective (inc.act (V := V)) :=
  fun a b eq => (retract a).symm.trans ((congrArg back.act eq).trans (retract b))

theorem missing (a : PExpr SingleV) : ¬ Nonempty (Old (term Γ a (B (.var m)))) := by
  rintro ⟨d⟩
  have g : (prior sparse).Fits Γ (index 0) :=
    (prior sparse).extend (fun v => v.elim) (show Has (val (.number 0)) natural from rfl)
  have p := prior_valid sparse (fun _ h => h.elim) d _ g
  change Has ((prior sparse).eval (index 0) a) ((prior sparse).eval (index 0) (B (.var m))) at p
  rw [eval_B] at p
  generalize (prior sparse).eval (index 0) a = x at p
  cases x with
  | inl v => exact Nat.not_lt_zero _ p.2
  | inr => contradiction

theorem no_back (r : SyntaxMap (Ext source) projectionSignature) (h : Retraction r)
    (send : ∀ j, Proof source j → Old (j.map r)) : False := by
  have p := send _ (Contextual.given (row := row source) (.inr (.choose false)))
  change Old (term ((keyCtx source).map r) (r.act (leaf recent false))
    (r.act (fiber source recent))) at p
  have hk : (keyCtx source).map r = Γ := by
    change (Context.extend .empty (indexTy source)).map r = _
    rw [Context.map, ← include_index, h]
    rfl
  have eq : fiber source (recent (V := Empty)) = inc.act (B (V := K) (.var m)) :=
    (include_fiber (V := K) (.var m)).symm
  rw [hk, eq, h] at p
  exact missing _ ⟨p⟩

end SquareKit.NativeBit.Reflection
