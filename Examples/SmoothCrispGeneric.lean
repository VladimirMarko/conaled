import SquareKit.Internal.Cubical.SmoothCrispGeneric

/-! Use the same inducer and computation line after a change of arguments. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothCrispGeneric
open CategoryTheory Limits SquareKit.Cubical SmoothModes IndexedTree Presheaf Points StageFilling Crisp
universe u
variable {A K : Context.{u}} {D M X : Ordinary.{u}} (p : A ⟶ K) (θ : δ (V p) ⟶ D)
    {q : M ⟶ D} (Q : LocalOperations q)

theorem specialize (a : X ⟶ δ (pullback p (branches p θ q))) :
    (a ≫ delta (j (last p θ q))) ≫ result Q θ ≫ pullback.fst q (family p θ q) =
      a ≫ datum p θ q ∧
    (computation (induce_over p θ Q.lawful)).line
      (a ≫ (witness p θ Q.lawful).choose) = Line.const (a ≫ datum p θ q) := by
  constructor
  · erw [result_value, Category.assoc, on_box]
  · rw [Vertical.Along.line_pre, (witness p θ Q.lawful).choose_spec.2]
    rfl

variable {p θ} {F : Composition (delta p)} (hF : F.Lawful)
    {g : δ K ⟶ unitContext} {G : Composition g} (hG : G.Lawful)

theorem induction_apply (a : X ⟶ δ (V (last p θ q))) :
    let f := delta (base (last p θ q)) ≫ delta (branches p θ q) ≫ g
    let r := Crisp.target (q := q) θ
    ∃ y : X ⟶ pullback (SectionSpace.display f (𝟙 _) r) f,
      y ≫ pullback.fst _ _ = a ≫ f ≫ (inductionRule hF Q θ hG).term ∧
      y ≫ pullback.snd _ _ = a ∧
      (y ≫ SectionSpace.evaluation f (𝟙 _) r) ≫ pullback.fst q (family p θ q) =
        a ≫ induce p θ Q.lawful := by
  obtain ⟨y, l, r, e⟩ := close_apply (inductionArgs hF Q θ hG)
    (Q.pull (IsPullback.of_hasPullback q (family p θ q))) (result_over Q θ) a
  refine ⟨y, l, r, ?_⟩
  erw [e, Category.assoc, result_value]
  rfl

theorem beta_apply (a : X ⟶ δ (pullback p (branches p θ q))) :
    let f := delta (last p θ q) ≫ delta (branches p θ q) ≫ g
    let d := computation (induce_over p θ Q.lawful)
    ∃ y : X ⟶ pullback (SectionSpace.display f (𝟙 _) d.display) f,
      y ≫ pullback.fst _ _ = a ≫ f ≫ (betaRule hF Q θ hG).term ∧
      y ≫ pullback.snd _ _ = a ∧
      d.line (y ≫ SectionSpace.evaluation f (𝟙 _) d.display) =
        Line.const (a ≫ datum p θ q) := by
  obtain ⟨y, l, r, e⟩ := close_apply (computationArgs hF Q θ hG)
    (Q.paths (computation (induce_over p θ Q.lawful))) (witness p θ Q.lawful).choose_spec.1 a
  refine ⟨y, l, r, ?_⟩
  erw [e]
  exact (specialize p θ Q a).2

example := ruleCode.{0}
example := computationCode.{0}
end Examples.SmoothCrispGeneric
