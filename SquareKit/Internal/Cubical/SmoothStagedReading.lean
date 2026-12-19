import SquareKit.Internal.Cubical.SmoothStagedInstance
import SquareKit.Internal.Cubical.SmoothOpenDecode

/-! Retain the two Family rules and the original run before choosing any
typed argument. Each use supplies both matches and reads the same transport. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace Recenter
  Mixed Decoding Diagonal
universe u
namespace AtType
variable {A X K : Context.{u+1}} {r : X ⟶ A} {x : A ⟶ X} {π : A ⟶ K}
    (E : AtType π r x)

structure Stages where
  T : Ordinary.{u+1}
  B : Ordinary.{u+1}
  p : T ⟶ δ E.B
  j : δ E.Y ⟶ B
  l : B ⟶ T
  presentation : Presentation (delta E.r) (delta E.y) (j ≫ l) p
  binding : Binding presentation E.π E.point decoderOps.{u}
  inner : Universal j (l ≫ p) (toUnit PatchCode.V.{u})
  outer : Universal l p (toUnit PatchCode.V.{u})
  original : Diagonal.Along E.point presentation inner outer binding.before binding.familyName
  agrees : E.rule = binding.rule

namespace Stages
variable {E} (G : E.Stages)
    {M U : Ordinary.{u+1}} {d : M ⟶ U} {P : δ X ⟶ U} {z : δ A ⟶ M}
    {Q : LocalOperations d} {s : SmallFibers.{u+1,u} d} (V : E.Result Q s P z)

def Reads : Prop :=
  ∃ W : Instance G.binding.rule π r x E.l E.m E.n (classifyLocal s Q).map
      (classifyLocal s Q).code P d z,
    W.parameter = V.parameter ∧ W.firstMap = V.firstMap ∧ W.pathMap = V.pathMap ∧
    W.value = V.value ∧ W.beta = V.beta ∧
    (∃ S : G.binding.Supplied W G.inner G.outer,
      S.first.result.value = (G.binding.datumMap.paste (G.binding.argumentMap W)).mid ≫
        G.original.first.result.value) ∧
    Realized.Reads G.binding.afterDatum.pulled decoderOps.lawful
      (Diagonal.datum_over E.π E.r E.y E.point _ localMap)
      (G.binding.afterDatum.family_leaf G.binding.computes) G.binding.rule
      (delta V.firstMap) (delta V.pathMap)
      (V.value ≫ (classifyLocal s Q).map) (V.beta.post (classifyLocal s Q).map)

theorem read : G.Reads (s := s) V := by
  have h : ∃ W : Instance G.binding.rule π r x E.l E.m E.n (classifyLocal s Q).map
      (classifyLocal s Q).code P d z,
      W.parameter = V.parameter ∧ W.firstMap = V.firstMap ∧ W.pathMap = V.pathMap ∧
      W.value = V.value ∧ W.beta = V.beta := by
    rw [← G.agrees]
    exact ⟨V, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨W, a, b, c, v, l⟩ := h
  obtain ⟨_, S, _, e, _⟩ := G.binding.supply W G.original
  refine ⟨W, a, b, c, v, l, ⟨S, e⟩, ?_⟩
  rw [← b, ← c, ← v, ← l]
  exact G.binding.read W

end Stages
end AtType

namespace Syntax.PathCode
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt}
    {C₀ : LocalCode F.operations decoderOps.{u}}

theorem stages (h : N.Induces C₀ E) : Nonempty E.Stages := by
  obtain ⟨H, J, I, O, ⟨R⟩, rfl⟩ := h
  exact ⟨⟨_, _, _, _, _, H.presentation (F.operations.pull N.h), J, I, O, R, rfl⟩⟩

end Syntax.PathCode
end SquareKit.Cubical.SmoothModes.Crisp
