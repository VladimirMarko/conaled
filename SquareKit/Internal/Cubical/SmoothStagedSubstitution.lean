import SquareKit.Internal.Cubical.SmoothStagedReading
import SquareKit.Internal.Cubical.SmoothBoxInputChange
import SquareKit.Internal.Cubical.SmoothMotiveSubstitution

/-! Substitution in the two crisp inductions. Identify the applications
before reading the Family, even when the path display changes type. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed
universe u v
namespace AtType.Stages
variable {A X K : Context.{u+1}} {r : X ⟶ A} {x : A ⟶ X} {π : A ⟶ K}
    {E : AtType π r x} (G : E.Stages)
    {M U : Ordinary.{u+1}} {d : M ⟶ U} {P P' : δ X ⟶ U} {z z' : δ A ⟶ M}
    {Q : LocalOperations d} {s : SmallFibers.{u+1,u} d}

inductive Together (G : E.Stages) {M U : Ordinary.{u+1}} {d : M ⟶ U}
    {Q : LocalOperations d} {s : SmallFibers.{u+1,u} d} {P : δ X ⟶ U} {z : δ A ⟶ M}
    (S : E.Result Q s P z) :
    {M' U' : Ordinary.{u+1}} → {d' : M' ⟶ U'} → {Q' : LocalOperations d'} →
    {s' : SmallFibers.{u+1,u} d'} → {P' : δ X ⟶ U'} → {z' : δ A ⟶ M'} →
    E.Result Q' s' P' z' → Prop where
  | same (h : G.Reads (s := s) S) : Together G S (s' := s) S

theorem together (S : E.Result Q s P z) (J : E.Result Q s P' z') (a : P = P') (b : z = z') :
    G.Together (s := s) S (s' := s) J := by
  subst P' z'
  rw [result_unique S J]
  exact .same (G.read J)

variable {H : Line (δ A) M} {m n : Bool → (δ X ⟶ M)}
    {e : Along d P m} {e' : Along d P n}

theorem paths (S : E.PathResult e Q s H) (J : E.PathResult e' Q s H) (a : m = n) :
    G.Together (s := path_small e s) S.term (s' := path_small e' s) J.term := by
  subst n
  rw [PathResult.unique S J]
  exact .same (G.read J.term)

end AtType.Stages

namespace Syntax
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (G : E.Stages)

namespace BoxInput
variable {I J K L : Type v} (f : Assignment I J K L) (s : Valuation N K L)
    (a : Input I J) (S : Run E s (a.subst f)) (W : Run E (act f s) a)

theorem staged :
    G.Together (s := N.marked.box_small (SmallFibers.pull N.small N.h)) S
      (s' := N.marked.box_small (SmallFibers.pull N.small N.h)) W ∧
    line S = line W ∧ square S = square W :=
  ⟨G.together S W (endpoint_subst f s a.endpoint) (datum_subst f s a.datum),
    square_subst f s a S W⟩

end BoxInput

namespace Motive
open Datum
variable {D : N.Decoder E} {U V : Scope.{v}} {i j : Node}
    {r : Valuation D U} {s : Valuation D V} {f : Substitution U V} (h : Acts r f s)
    {a : Input U i j} {H : DatumLine N}

def Shared (G : E.Stages) (S : Run r a H) (J : Run s (a.subst f) H) : Prop :=
    G.Together (s := AtType.path_small (along r a) N.code.innerCode.small) S.term
      (s' := AtType.path_small (along s (a.subst f)) N.code.innerCode.small) J.term

include h in
theorem staged (S : Run r a H) (J : Run s (a.subst f) H) :
    Shared G S J ∧
    value r a S = value s (a.subst f) J ∧ betaSquare r a S = betaSquare s (a.subst f) J :=
  ⟨G.paths (s := N.code.innerCode.small) S J (ends_subst a h).symm, (compare_subst h S J).2.2.2⟩

end Motive
end Syntax
end SquareKit.Cubical.SmoothModes.Crisp
