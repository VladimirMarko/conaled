import Examples.NativeBitMerges

/-! When does substitution preserve rejection as well as acceptance? -/
namespace SquareKit.NativeBit.Reflection.Telescope
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
variable {V W : Type}

section
variable {G : Frame V} {H : Frame W}

theorem rename_injective {ρ : V → W} (h : Function.Injective ρ) :
    Function.Injective (renameWord ρ) := by
  intro x
  induction x with
  | var => intro y; cases y <;> simp [renameWord, h.eq_iff]
  | successor x ih | double x ih =>
    intro y eq
    cases y <;> simp only [renameWord, IndexTerm.successor.injEq, IndexTerm.double.injEq] at eq
    all_goals first | contradiction | exact congrArg _ (ih eq)

namespace Query

variable [DecidableEq V] [DecidableEq W]

theorem forward (u : Action G H) (q : Query G) (h : q.check = true) :
    (q.map u).check = true := by
  apply (exact_check _).mpr
  refine ⟨retain source ?_⟩
  unfold claim
  rw [map_form]
  exact u.act q.form (q.certify h)

/-- Test injectivity on witnessed forms alone. Payload names only need
separation inside a single normal fiber. -/
def Separates (u : Action G H) : Prop :=
  (∀ x y : Key G, renameWord u.name x.nf = renameWord u.name y.nf → x.nf = y.nf) ∧
  (∀ p q : Item G, p.key.nf = q.key.nf →
    p.origin.map u.name = q.origin.map u.name → p.origin = q.origin)

theorem stable_iff (u : Action G H) :
    (∀ q : Query G, (q.map u).check = q.check) ↔ Separates u := by
  constructor
  · intro all
    constructor
    · intro x y eq
      have h := all (.equal x y)
      have a : ((Query.equal x y).map u).check = true := (match_iff _ _).mpr eq
      rw [h] at a
      exact (match_iff _ _).mp a
    · intro p q e o
      have h := all (.same p q p.key)
      have a : ((Query.same p q p.key).map u).check = true := by
        simp only [map, check, Item.map, Key.map, Bool.and_eq_true, match_iff, decide_eq_true_eq]
        exact ⟨⟨trivial, congrArg _ e.symm⟩, o⟩
      rw [h] at a
      simp only [check, Bool.and_eq_true, match_iff, decide_eq_true_eq] at a
      exact a.2
  rintro ⟨indices, slots⟩ q
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_, forward u q⟩
  cases q with
  | equal x y =>
    intro h
    exact (match_iff _ _).mpr (indices x y ((match_iff _ _).mp h))
  | member p z =>
    intro h
    exact (match_iff _ _).mpr (indices p.key z ((match_iff _ _).mp h))
  | same p q z =>
    simp only [map, check, Item.map, Key.map, Bool.and_eq_true, match_iff, decide_eq_true_eq]
    rintro ⟨⟨a, b⟩, c⟩
    have l := indices p.key z a
    have r := indices q.key z b
    exact ⟨⟨l, r⟩, slots p q (l.trans r.symm) c⟩

theorem stable (u : Action G H) (q : Query G) (inj : Function.Injective u.name) :
    (q.map u).check = q.check := by
  have o : Function.Injective (Option.map u.name) := by
    intro x y
    cases x <;> cases y <;> simp [inj.eq_iff]
  exact (stable_iff u).mpr
    ⟨fun _ _ e => rename_injective inj e, fun _ _ _ e => o e⟩ q

theorem unused (a : Binder G) (q : Query G) : (q.map a.older).check = q.check :=
  stable _ _ Sum.inr_injective

end Query
end

section
variable {X : Type} {G : Frame V} {H : Frame W} {K : Frame X}

def Action.identity (G : Frame V) : Action G G where
  name := id
  typed := TypedSubstitution.identity (TypedSubstitution.fullProjectionStructural false) _ G.wf
  restrict _ := rfl

def Action.comp (u : Action G H) (v : Action H K) : Action G K where
  name := v.name ∘ u.name
  typed := by
    refine ⟨K.wf, fun i => ?_⟩
    have h := TypedSubstitution.substituteFullProjection false (u.typed.component i) K.ctx _ v.typed
    change Old (term _ _ (Expr.subst _ (Expr.subst _ _))) at h
    rw [Expr.subst_comp] at h
    exact h
  restrict f := by
    rw [← Function.comp_assoc, v.restrict, u.restrict]
    rfl

namespace Query

theorem form_identity (q : Query G) : (q.map (Action.identity G)).form = q.form := by
  rw [map_form]
  change q.form.rename id = _
  cases q.form <;> simp [Form.rename]

theorem form_comp (u : Action G H) (v : Action H K) (q : Query G) :
    ((q.map u).map v).form = (q.map (u.comp v)).form := by
  rw [map_form, map_form, map_form]
  change _ = q.form.rename (v.name ∘ u.name)
  cases q.form <;> simp only [Form.rename, Expr.rename_comp]

/-- Compare observable answers without identifying proof trees. -/
theorem check_comp [DecidableEq X] (u : Action G H) (v : Action H K) (q : Query G) :
    ((q.map u).map v).check = (q.map (u.comp v)).check := by
  apply Bool.eq_iff_iff.mpr
  rw [exact_check, exact_check]
  unfold claim
  rw [form_comp]

end Query
end

end SquareKit.NativeBit.Reflection.Telescope
