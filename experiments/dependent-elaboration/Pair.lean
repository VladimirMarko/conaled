import SquareKit.FiniteOverlap.CompositionComponents

/-! Component formula for the composite pair modification. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace GlobalPairResolvedTarget
open CategoryTheory Bicategory SquareKit GlobalPair GlobalPairEvaluation GlobalPairResolvedEvaluation
open IndexedDiagram IndexedMap IndexedMapTriple IndexedMapComposition FiniteHigherCell
open PseudofunctorMapping PseudofunctorPostcomposition PseudofunctorComposition GlobalPairAssembly
open scoped Pseudofunctor.StrongTrans
variable {I : Type} [PartialOrder I] {F S T : IndexedDiagram.Core I}
  (H : PairData F S) (K : PairData S T) {i j k : I} (hij : i < j) (hjk : j < k) (x : F.fiber k)
set_option quotPrecheck false
local notation "r12" => (F.restriction hjk)
local notation "r01" => (F.restriction hij)
local notation "s12" => (S.restriction hjk)
local notation "s01" => (S.restriction hij)
local notation "t01" => (T.restriction hij)
local notation "t12" => (T.restriction hjk)
local notation "h0" => (H.obj i)
local notation "h1" => (H.obj j)
local notation "h2" => (H.obj k)
local notation "k0" => (K.obj i)
local notation "k1" => (K.obj j)
local notation "k2" => (K.obj k)
local notation "q01" => (k0).map ((H.edge hij).hom.app ((r12).obj x)) ≫
  (K.edge hij).hom.app ((h1).obj ((r12).obj x))
local notation "tc" => (T.comparison hij hjk).hom.app ((k2).obj ((h2).obj x))

theorem replay : appIso (targetFace H.toRawMap K hij hjk) x =
    leftPastedAppIso (triangleMap (composePairs H K) hij hjk) x ≪≫
    whiskerRightIso (composeApp H.toRawMap K.toRawMap hij ((r12).obj x))
      ((t01).map (((rawCompose H.toRawMap K.toRawMap).edge hjk).hom.app x) ≫ tc) ≪≫
    whiskerLeftIso q01 (whiskerRightIso
      ((t01).map₂Iso (composeApp H.toRawMap K.toRawMap hjk x)) tc) := by
/-
  trace "target statement elaborated"
  let M := rawCompose H.toRawMap K.toRawMap
  let a := GlobalPairClean.first M hij hjk
  let b := GlobalPairClean.second M hij hjk
  let c := GlobalPairClean.third M hij hjk
  let eFa := (comp_assoc r12 r01 ((h0).comp k0)).symm
  let eGa := (comp_assoc r12 ((h1).comp k1) t01).symm
  let eHb := comp_assoc ((h2).comp k2) t12 t01
  let e : ((r12).comp ((h1).comp k1)).comp t01 =
      ((r12).comp h1).comp ((k1).comp t01) := by simp only [comp_assoc]
  let sh := shift_triple a b c e rfl
  let da := rebase_rebase (preTrans r12 (M.edge hij).hom)
    eFa eGa rfl rfl rfl e rfl rfl
  let db := rebase_rebase (postTrans t01 (M.edge hjk).hom)
    rfl eHb rfl rfl e rfl rfl rfl
  trace "target local definitions elaborated"
  have hsh := eq_of_heq (eqToIso_app sh x)
  have hda := eq_of_heq (eqToIso_app da x)
  have hdb := eq_of_heq (eqToIso_app db x)
  trace "target eqToIso evaluations elaborated"
  have hm := eq_of_heq (rebaseIso_app eFa (eGa.trans e) rfl rfl
    ((pre r12).map₂Iso (edgeNormalization r01 s01 t01 h1 h0 k1 k0 (H.edge hij) (K.edge hij))) x)
  have hn := eq_of_heq (rebaseIso_app e eHb rfl rfl
    ((post t01).map₂Iso (edgeNormalization r12 s12 t12 h2 h1 k2 k1 (H.edge hjk) (K.edge hjk))) x)
  trace "target rebase evaluations elaborated"
  simp only [targetFace, appIso_trans, appIso_whiskerLeft, appIso_whiskerRight]
  trace "targetFace unfolded"
  erw [hsh, hda, hdb, hm, hn]
  trace "target transports rewritten"
  erw [appIso_pre, appIso_post,
    RootTypedEdge.edge_component H.toRawMap K.toRawMap hij ((r12).obj x),
    RootTypedEdge.edge_component H.toRawMap K.toRawMap hjk x,
    GlobalPairResolvedClean.clean_component (composePairs H K) hij hjk x]
  trace "target components rewritten"
  apply Iso.ext
  dsimp only [a, b, c, M, GlobalPairClean.first, GlobalPairClean.second, GlobalPairClean.third,
    rebase, tf, ts, nij, njk, normalizedEdge, preTrans, postTrans, rawCompose]
  simp [Category.assoc]
-/
  erw [targetFace_component, GlobalPairResolvedClean.clean_component (composePairs H K) hij hjk x]
end GlobalPairResolvedTarget
end SquareKit.FiniteOverlap
