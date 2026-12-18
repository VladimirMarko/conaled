import Applications.Containers.Completion
import Applications.AD.ScalarSensitivity

/-! The exact quotient seen by a shared differentiable interpretation. -/
namespace Applications.AD.Scalar
open Applications.Containers OpenTerm Completion
noncomputable section
variable {I V : Type}

/-- Descent along a naming map, without a surjectivity hypothesis. -/
def Compatible (a : I → V) (z : I → ℝ) : Prop :=
  ∀ i j, a i = a j → z i = z j

theorem compatible_iff (a : I → V) (z : I → ℝ) :
    Compatible a z ↔ ∃ x : V → ℝ, x ∘ a = z := by
  classical
  constructor
  · intro h
    refine ⟨fun v => if hv : ∃ i, a i = v then z hv.choose else 0,?_⟩
    funext i
    have e : ∃ j, a j = a i := ⟨i,rfl⟩
    simp only [Function.comp_apply,dite_eq_left e]
    exact h _ _ e.choose_spec
  · rintro ⟨x,rfl⟩ i j h
    exact congrArg x h

section
variable [Fintype I] [Fintype V]


theorem kernel (a : I → V) (f g : DMap (I → ℝ) ℝ) :
    tie a f = tie a g ↔ ∀ z, Compatible a z → f.primal z = g.primal z := by
  constructor
  · intro e z h
    obtain ⟨x,rfl⟩ := (compatible_iff a z).mp h
    exact congrArg (fun q : DMap (V → ℝ) ℝ => q.primal x) e
  · intro h
    exact DMap.ext (fun x => h _ ((compatible_iff a _).mpr ⟨x,rfl⟩))

theorem tangent_kernel (a : I → V) (f g : DMap (I → ℝ) ℝ) (x : V → ℝ) :
    (tie a f).derivative x = (tie a g).derivative x ↔
      ∀ v, Compatible a v → f.derivative (x ∘ a) v = g.derivative (x ∘ a) v := by
  constructor
  · intro e v h
    obtain ⟨w,rfl⟩ := (compatible_iff a v).mp h
    exact DFunLike.congr_fun e w
  · intro h
    exact ContinuousLinearMap.ext (fun v => h _ ((compatible_iff a _).mpr ⟨v,rfl⟩))

end

/-- Real-valued functions on assignments, without smoothness requirements. -/
def functions : Target where
  C V := (V → ℝ) → ℝ
  var i x := x i
  sub t σ x := t (fun v => σ v x)
  left _ _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

def meaning : Completion.Model sig functions where
  act t := eval realOps t
  unit _ := rfl
  sub t σ := funext (fun x => subst _ t σ x)

/-- The independent consumer from the stream compiler is precisely
evaluation of the canonical exact presentation. -/
theorem independent_meaning (t : Term V) (z : Addr t → ℝ) :
    (consumer t).primal z = eval realOps (Completion.independent t) z := by
  have m : Model realOps realOps id :=
    ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨y,h,e⟩ := read_values m (Completion.independent t) 0 z []
  rw [numbered,← List.ofFn_eq_map,List.append_nil] at h
  rw [independent]
  have k := rename (stream realOps) (Completion.independent t)
    (ports t).get (fun _ => next 0)
  rw [recover] at k
  rw [k]
  exact (congrArg Prod.fst h).trans e

end

/-- Use the linear interpretation and the independently constructed
port assignment to recover the shared evaluator. -/
theorem extension [Finite V] (t : Term V) (x : V → ℝ) :
    ((universal sig functions).symm meaning.restrict).act t x =
      (consumer t).primal (x ∘ (ports t).get) :=
  (independent_meaning t _).symm

/-- Compare presentations with different arities by one joint assignment.
Agreement within each side alone would miss cross-side sharing. -/
theorem joint_kernel {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    (a : I → V) (b : J → V) (f : DMap (I → ℝ) ℝ) (g : DMap (J → ℝ) ℝ) :
    tie a f = tie b g ↔ ∀ z, Compatible (Sum.elim a b) z →
      f.primal (z ∘ Sum.inl) = g.primal (z ∘ Sum.inr) := by
  exact kernel (Sum.elim a b) (tie Sum.inl f) (tie Sum.inr g)

noncomputable section
attribute [local instance] Fintype.ofFinite

private def bundle {W : Type} [Finite V] [Finite W] (f : V → DMap (W → ℝ) ℝ) :
    DMap (W → ℝ) (V → ℝ) where
  primal x i := (f i).primal x
  derivative x := ContinuousLinearMap.pi (fun i => (f i).derivative x)
  correct x := hasFDerivAt_pi.mpr (fun i => (f i).correct x)

def differentiable : Target where
  C V := DMap (V → ℝ) ℝ
  var i := DMap.linear (ContinuousLinearMap.proj i)
  sub t σ := t.comp (bundle σ)
  left _ _ := DMap.ext (fun _ => rfl)
  right _ := DMap.ext (fun _ => rfl)
  assoc _ _ _ := DMap.ext (fun _ => rfl)

def compiledModel : Completion.Model sig differentiable where
  act t := compile t
  unit i := compile_var i
  sub t σ := by
    apply DMap.ext
    intro x
    change (compile (t.subst σ)).primal x =
      (compile t).primal (fun v => (compile (σ v)).primal x)
    simp only [correct,subst]

theorem compiled_extension [Finite V] (t : Term V) :
    ((universal sig differentiable).symm compiledModel.restrict).act t = compile t :=
  congrArg (fun m : Completion.Model sig differentiable => m.act t)
    ((universal sig differentiable).symm_apply_apply compiledModel)


def primalHom : Hom differentiable functions where
  act f := DMap.primal f
  unit _ := rfl
  sub _ _ := rfl

theorem forget_extension [Finite V] (t : Term V) :
    ((universal sig functions).symm (primalHom.post compiledModel.restrict)).act t =
      primalHom.act (compiledModel.act t) := by
  rw [natural]
  exact congrArg primalHom.act (compiled_extension t)

end
end Applications.AD.Scalar
