import SquareKit.DependentValueSubstitution
import SquareKit.DependentPairPresentations

/-! A syntactic value restriction for the raw projection presentation.
It is independent of the typing judgments for dependent pairs. -/
namespace SquareKit.ProjectionValues
open DependentTheoryMaps DependentPairPresentations

def discipline : Discipline projectionSignature where
  value s := s = ProjectionSymbol.pair
  requiresValue s i := match s with
    | .pair | .fst | .snd => 2 ≤ i.val
    | _ => False

variable {V W : Type}
abbrev Value (t : PExpr V) := discipline.Fits True t
abbrev Allowed (t : PExpr V) := discipline.Fits False t

theorem pair {A a b : PExpr V} {B : PExpr (Fin 1 ⊕ V)}
    (hA : Allowed A) (hB : Allowed B) (ha : Value a) (hb : Value b) :
    Value (Projection.pair A B a b) := by
  refine ⟨fun _ => rfl,?_⟩
  intro i
  fin_cases i
  · exact (hA.rename Sum.inr).weaken (by simp [discipline])
  · exact hB.weaken (by simp [discipline])
  · exact (ha.rename Sum.inr).relax
  · exact (hb.rename Sum.inr).relax

theorem fst {A p : PExpr V} {B : PExpr (Fin 1 ⊕ V)}
    (hA : Allowed A) (hB : Allowed B) (hp : Value p) :
    Allowed (Projection.fst A B p) := by
  refine ⟨False.elim,?_⟩
  intro i
  fin_cases i
  · exact (hA.rename Sum.inr).weaken (by simp [discipline])
  · exact hB.weaken (by simp [discipline])
  · exact (hp.rename Sum.inr).relax

example (x : V) {σ : V → PExpr W} (h : discipline.Values σ) :
    Allowed (Expr.subst σ
      (Projection.fst (.var x) (.var (.inl 0))
        (Projection.pair (.var x) (.var (.inl 0)) (.var x) (.var x)))) := by
  apply Discipline.Fits.subst _ h
  apply fst
  · trivial
  · trivial
  · apply pair <;> trivial

example (A : PExpr V) (B : PExpr (Fin 1 ⊕ V)) (p : PExpr V) :
    ¬ Value (Projection.fst A B p) := by
  intro h
  have e : ProjectionSymbol.fst = .pair := h.1 trivial
  contradiction

end SquareKit.ProjectionValues
