import SquareKit.DependentTheoryMaps
import Mathlib.Logic.Equiv.Basic

namespace SquareKit.DependentTheoryMaps

/-- Build each target child from one source child. Free names are unchanged.
A source slot is sent to a slot in that target child. -/
structure Alignment (S T : Signature) where
  symbol : S.Symbol → T.Symbol
  child : ∀ s, Fin (T.arity (symbol s)) ≃ Fin (S.arity s)
  slot : ∀ s i, Fin (S.binds s (child s i)) ≃ Fin (T.binds (symbol s) i)

namespace Alignment
variable {S T U : Signature} {V W : Type}

theorem lift_slot {m n : Nat} (e : Fin m → Fin n) (f : V → Expr T W)
    (a : Expr T (Fin m ⊕ V)) :
    Expr.subst (Expr.lift f) (Expr.rename (Sum.map e id) a) =
      Expr.rename (Sum.map e id) (Expr.subst (Expr.lift f) a) := by
  rw [Expr.subst_rename, Expr.rename_subst]
  congr 1
  funext x
  cases x with
  | inl => rfl
  | inr => simp [Function.comp_def,Expr.lift]

def operations (p : Alignment S T) : OperationMap S T where
  operation s a := .app (p.symbol s) fun i =>
    Expr.rename (Sum.map (p.slot s i) id) (a (p.child s i))
  natural := by
    intro V W f s a
    rw [Expr.subst]
    congr 1
    funext i
    exact lift_slot _ _ _

def refl (S : Signature) : Alignment S S where
  symbol := id
  child _ := Equiv.refl _
  slot _ _ := Equiv.refl _

def thenMap (p : Alignment S T) (q : Alignment T U) : Alignment S U where
  symbol s := q.symbol (p.symbol s)
  child s := (q.child (p.symbol s)).trans (p.child s)
  slot s i := (p.slot s (q.child (p.symbol s) i)).trans (q.slot (p.symbol s) i)

theorem refl_act (t : Expr S V) : (refl S).operations.act t = t := by
  induction t with
  | var => rfl
  | @app W s a ih =>
    refine congrArg (Expr.app (S := S) (V := W) s) (funext fun i => ?_)
    change Expr.rename (Sum.map id id) ((refl S).operations.act (a i)) = a i
    rw [Sum.map_id_id,Expr.rename_id]
    exact ih i

theorem then_act (p : Alignment S T) (q : Alignment T U) (t : Expr S V) :
    (p.thenMap q).operations.act t = q.operations.act (p.operations.act t) := by
  induction t with
  | var => rfl
  | @app W s a ih =>
    refine congrArg (Expr.app (S := U) (V := W) (q.symbol (p.symbol s))) (funext fun i => ?_)
    let j := q.child (p.symbol s) i
    let k := p.child s j
    let f := p.slot s j
    let g := q.slot (p.symbol s) i
    change Expr.rename (Sum.map (g ∘ f) id) ((p.thenMap q).operations.act (a k)) =
      Expr.rename (Sum.map g id)
        (q.operations.act (Expr.rename (Sum.map f id) (p.operations.act (a k))))
    rw [OperationMap.act_rename, Expr.rename_comp, ih]
    congr 1
    funext x
    cases x <;> rfl

end Alignment
end SquareKit.DependentTheoryMaps
