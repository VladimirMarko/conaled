import Examples.NativeBitBuild
import Examples.NativeBitTest

/-! Compare the observable substituted requests, including the earlier case of name maps. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
variable {V W X : Type} {G : Frame V} {H : Frame W} {K : Frame X}

namespace Images
variable (u : Images G H)

/-- Reuse the inventory of a checked substitution to obtain identity. -/
def identity : Images G G where
  raw := Expr.var
  typed := (Action.identity G).typed
  entry i := by
    cases u.entry i with
    | root x r n => exact .root x r n x r
    | payload p r o => exact .payload p r o p r

def comp [DecidableEq X] (v : Images H K) : Images G K where
  raw i := Expr.subst v.raw (u.raw i)
  typed := by
    refine ⟨K.wf, fun i => ?_⟩
    have h := TypedSubstitution.substituteFullProjection false (u.typed.component i) K.ctx _ v.typed
    change Old (term _ _ (Expr.subst _ (Expr.subst _ _))) at h
    rw [Expr.subst_comp] at h
    exact h
  entry i := by
    cases u.entry i with
    | root x r n y e => exact .root x r n (v.key y) (congrArg (Expr.subst v.raw) e)
    | payload p r o q e => exact .payload p r o (v.item q) (congrArg (Expr.subst v.raw) e)

variable [DecidableEq V] [DecidableEq W] [DecidableEq X]

omit [DecidableEq V] in
theorem forms (v : Images H K) (q : Query G) :
    (v.query (u.query q)).form = ((u.comp v).query q).form := by
  rw [query_form, query_form, query_form, Form.subst_comp]
  rfl

omit [DecidableEq V] in
theorem answers (v : Images H K) (q : Query G) :
    (v.query (u.query q)).check = ((u.comp v).query q).check := by
  apply Bool.eq_iff_iff.mpr
  rw [Query.exact_check, Query.exact_check]
  unfold Query.claim
  rw [forms]

theorem forward (q : Query G) (accepted : q.check = true) : (u.query q).check = true := by
  apply (Query.exact_check _).mpr
  refine ⟨retain source ?_⟩
  unfold Query.claim
  rw [query_form]
  exact q.specialize (q.certify accepted) _ _ u.typed

theorem verify_rejection [Fintype V] :
    u.verify = true ↔ ∀ q : Query G, q.check = false → (u.query q).check = false := by
  rw [verify_iff]
  refine ⟨fun stable q h => (stable q).trans h, fun reject q => ?_⟩
  cases h : q.check
  · exact reject q h
  · exact u.forward q h

theorem name_case (a : Action G H) (e : u.raw = Expr.var ∘ a.name) :
    u.Stable ↔ Query.Separates a := by
  rw [← Query.stable_iff]
  have eq (q : Query G) : (u.query q).form = (q.map a).form := by
    rw [query_form, Query.map_form, e]
    cases q.form <;> simp only [Form.subst, as_rename, Form.rename]
  have checks (q : Query G) : (u.query q).check = (q.map a).check := by
    apply Bool.eq_iff_iff.mpr
    rw [Query.exact_check, Query.exact_check]
    unfold Query.claim
    rw [eq]
  simp only [Stable, checks]

end Images
end SquareKit.NativeBit.Reflection.Telescope.Computed
