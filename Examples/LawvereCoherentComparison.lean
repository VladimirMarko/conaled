import SquareKit.Lawvere.CoherentComparison
import Examples.LawvereUniversal

/-! Nonskeletal, generator-sensitive and nullary clients of coherent normalization. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.LawvereCoherentComparison
open CategoryTheory SquareKit SquareKit.Lawvere SquareKit.Lawvere.CoherentComparison
open Examples.LawvereUniversal Examples.LawvereRecovery
universe u v u' v' u'' v''

example {S : Theory.{u,v}} {T : Theory.{u',v'}} :
    Quotient (homSetoid S T) ≃ S.operations.Map T.operations := homEquiv

example {S : Theory.{u,v}} {T : Theory.{u',v'}} {U : Theory.{u'',v''}}
    (F : Hom S T) (G : Hom T U) (t : S.operations.Op 0) :
    (normalize (Hom.comp F G)).map t = (normalize G).map ((normalize F).map t) := by
  rw [normalize_comp]
  rfl

example : normalize (Hom.id taggedTheory) = Operations.Map.id taggedTheory.operations :=
  normalize_id taggedTheory

example : Iso taggedInterpretation (realize (normalize taggedInterpretation)) :=
  realizeNormalize taggedInterpretation

example : (normalization taggedInterpretation).toNatIso.hom.app ⟨1⟩ ≫
    (canonical (Operations.operationMap taggedInterpretation)).generatorIso.hom =
      taggedInterpretation.generatorIso.hom :=
  (normalization taggedInterpretation).generator

example : QuotientTheory.operationsFunctor.map
    (QuotientTheory.projection.map (Hom.comp (Hom.id taggedTheory) (Hom.id taggedTheory))) =
    Operations.Map.id taggedTheory.operations := by
  rw [QuotientTheory.projection_normalization, Hom.id_comp, normalize_id]

/-- Forgetting the tag is a nonidentity interpretation with a nonskeletal source. -/
def fromTagged : Hom taggedTheory smoothOperations.theory :=
  ⟨forgetTag.asEquivalence.functor, inferInstance, CategoryTheory.Iso.refl _⟩

example : Iso fromTagged (realize (normalize fromTagged)) := realizeNormalize fromTagged

example : normalize (Hom.comp taggedInterpretation fromTagged) =
    (normalize taggedInterpretation).comp (normalize fromTagged) :=
  normalize_comp taggedInterpretation fromTagged

/-- Negation changes the chosen generator comparison even for the identity functor. -/
def negGenerator : smoothOperations.theory.generator ≅ smoothOperations.theory.generator where
  hom _ := Examples.Lawvere.smoothSymbol .neg
  inv _ := Examples.Lawvere.smoothSymbol .neg
  hom_inv_id := by
    funext i
    apply Subtype.ext
    funext x
    change -(-x (0 : Fin 1)) = x i
    rw [neg_neg, Fin.eq_zero i]
  inv_hom_id := by
    funext i
    apply Subtype.ext
    funext x
    change -(-x (0 : Fin 1)) = x i
    rw [neg_neg, Fin.eq_zero i]

def twisted : Hom smoothOperations.theory smoothOperations.theory :=
  ⟨𝟭 _, inferInstance, negGenerator⟩

theorem generator_nontrivial : twisted.generatorIso.hom ≠ (Hom.id smoothOperations.theory).generatorIso.hom := by
  intro h
  have he := congrArg (fun f => (f (0 : Fin 1)).val (fun _ => (3 : ℝ))) h
  change -(3 : ℝ) = 3 at he
  norm_num at he

example : (normalization twisted).toNatIso.hom.app ⟨1⟩ ≫
    (canonical (Operations.operationMap twisted)).generatorIso.hom = negGenerator.hom :=
  (normalization twisted).generator

def constantOne : (⟨0⟩ : smoothOperations.Context) ⟶ ⟨1⟩ :=
  fun _ => SmoothAlgebra.constant 0 1

/-- Ignoring generator comparisons would identify these functors, but loses the constant. -/
theorem twisted_not_coherent_identity : ¬ Nonempty (Iso twisted (Hom.id smoothOperations.theory)) := by
  rintro ⟨e⟩
  have hg : e.toNatIso.hom.app ⟨1⟩ = negGenerator.hom := by
    simpa only [Hom.id, Category.comp_id] using! e.generator
  have hz : e.toNatIso.hom.app ⟨0⟩ = 𝟙 (⟨0⟩ : smoothOperations.Context) := by
    funext i
    exact Fin.elim0 i
  have hn := e.toNatIso.hom.naturality constantOne
  change constantOne ≫ e.toNatIso.hom.app ⟨1⟩ = e.toNatIso.hom.app ⟨0⟩ ≫ constantOne at hn
  rw [hg, hz] at hn
  erw [Category.id_comp] at hn
  have he := congrArg (fun f => (f (0 : Fin 1)).val Fin.elim0) hn
  change -(1 : ℝ) = 1 at he
  norm_num at he

example : normalize twisted ≠ normalize (Hom.id smoothOperations.theory) := by
  intro h
  exact twisted_not_coherent_identity ((normalize_eq_iff _ _).mp h)
end Examples.LawvereCoherentComparison
