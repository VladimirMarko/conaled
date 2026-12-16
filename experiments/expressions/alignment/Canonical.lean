import Imprints
import Mathlib.Order.Hom.Set

namespace Aligned
open SquareKit.DependentTheoryMaps Projects

theorem canonical {T : Signature} {V : Type} {m n : Nat} (h : m = n)
    (a : Expr T (Fin m ⊕ V)) :
    Expr.rename (Sum.map (finCongr h) id) a =
      cast (congrArg (fun k => Expr T (Fin k ⊕ V)) h) a := by
  subst n
  change Expr.rename (Sum.map id id) a = a
  rw [Sum.map_id_id, Expr.rename_id]

theorem width {m n : Nat} (e : Fin m ≃ Fin n) : m = n := by
  simpa using Fintype.card_congr e

theorem ordered {m n : Nat} (e : Fin m ≃o Fin n) :
    e.toEquiv = finCongr (width e.toEquiv) := by
  have h := width e.toEquiv
  subst n
  exact congrArg (fun f : Fin m ≃o Fin m => f.toEquiv) (Subsingleton.elim e (OrderIso.refl _))

theorem unavailable : IsEmpty (Fin 2 ≃ Fin 0) :=
  ⟨fun e => Nat.succ_ne_zero 1 (width e)⟩

private theorem same {S T : Signature} {p q : OperationMap S T}
    (h : @p.operation = @q.operation) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem ordinary_split : direct.operations = Impressions.toSum := by
  apply same
  funext V s a
  cases s <;>
    refine congrArg (Expr.app (S := Impressions.sig) (V := V) _) (funext fun i => ?_) <;>
    exact canonical rfl (a i)

theorem project_split : project.operations = Installed.align := by
  apply same
  funext V s a
  rcases s with k|⟨⟩
  · exact congrArg (Expr.app (S := P_Imprint.user_lang) (V := V) (some k))
      (funext fun i => canonical rfl (a i))
  · refine congrArg (Expr.app (S := P_Imprint.user_lang) (V := V) P_Imprint.user_imprint)
      (funext fun i => ?_)
    change Fin 2 at i
    fin_cases i <;> exact canonical rfl _
end Aligned
