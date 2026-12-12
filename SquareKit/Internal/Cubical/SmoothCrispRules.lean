import SquareKit.Internal.Cubical.SmoothCrispFormation
import SquareKit.Internal.Cubical.SmoothCrispComputation

/-! Close the induction and computation terms over their crisp arguments. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling SectionSpace
universe u
variable {A K : Context.{u}} {D M : Ordinary.{u}} {p : A ⟶ K}
    {F : Composition (delta p)} (hF : F.Lawful)
    {q : M ⟶ D} (Q : LocalOperations q) (θ : δ (V p) ⟶ D)
    {g : δ K ⟶ unitContext} {G : Composition g} (hG : G.Lawful)

abbrev target := pullback.snd q (family p θ q)
def result := pullback.lift (induce p θ Q.lawful) (𝟙 _)
  ((induce_over p θ Q.lawful).trans (Category.id_comp _).symm)

theorem result_over : result Q θ ≫ target (q := q) θ = 𝟙 _ := pullback.lift_snd _ _ _
theorem result_value : result Q θ ≫ pullback.fst q (family p θ q) = induce p θ Q.lawful :=
  pullback.lift_fst _ _ _

structure Closed where
  carrier : Ordinary.{u}
  projection : carrier ⟶ unitContext
  operations : LocalOperations projection
  term : unitContext ⟶ carrier
  section_eq : term ≫ projection = 𝟙 _

def close {W B : Ordinary.{u}} {f : W ⟶ unitContext} {r : B ⟶ W} {z : W ⟶ B}
    {H : Composition f} (hH : H.Lawful) (R : LocalOperations r) (hz : z ≫ r = 𝟙 _) : Closed :=
  ⟨_, _, R.product (𝟙 _) hH, (abstractTerm f hz).left, Over.w _⟩

theorem close_apply {W B X : Ordinary.{u}} {f : W ⟶ unitContext} {r : B ⟶ W} {z : W ⟶ B}
    {H : Composition f} (hH : H.Lawful) (R : LocalOperations r) (hz : z ≫ r = 𝟙 _) (x : X ⟶ W) :
    ∃ y : X ⟶ pullback (display f (𝟙 _) r) f,
      y ≫ pullback.fst _ _ = x ≫ f ≫ (close hH R hz).term ∧
      y ≫ pullback.snd _ _ = x ∧ y ≫ evaluation f (𝟙 _) r = x ≫ z :=
  abstract_apply f hz x

def inductionRule := close (inductionArgs hF Q θ hG)
  (Q.pull (IsPullback.of_hasPullback q (family p θ q))) (result_over Q θ)

def betaRule := close (computationArgs hF Q θ hG)
  (Q.paths (computation (induce_over p θ Q.lawful))) (witness p θ Q.lawful).choose_spec.1
end SquareKit.Cubical.SmoothModes.Crisp
