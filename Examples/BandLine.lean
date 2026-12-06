import Applications.Geometry.BandLineDisplay
import Applications.Geometry.BandScheme
import Applications.Matroid.FusionClosure
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-! # Scalar-line controls

These cases retain noninvertible sheaf maps, exact finite nullity and native
open-cover recovery, and tensor factorization. Family classification remains separate.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite
open Applications.Matroid.Coefficients BandScalarSheaf BandLine
universe u
namespace Examples.BandLine

def integerScalars := (BandSpace.affineEnrichment ℤ).sheaf
def integerLine : Line integerScalars := Line.free integerScalars

/-- Multiplication by two is an actual map of line sheaves. -/
def twice : integerLine ⟶ integerLine :=
  integerLine.scalar (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)

theorem twice_not_bijective : ¬ Function.Bijective (twice.hom.app (op ⊤)) := by
  intro hb
  have h := (regular_scalar_bijective_iff integerScalars
    (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)).mp hb
  have hh := h.map (PointedMonoidSheaf.globalEquiv ℤ).toMonoidHom
  change IsUnit ((PointedMonoidSheaf.globalEquiv ℤ) (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)) at hh
  rw [PointedMonoidSheaf.globalEquiv_sectionOf] at hh
  norm_num [Int.isUnit_iff] at hh

theorem twice_preserves_null {U : Opens (PointedMonoidSheaf.space ℤ)}
    (s : Multiset (integerLine.Sections U)) (hs : integerLine.Null s) :
    integerLine.Null (s.map (twice.hom.app (op U))) := Line.map_null twice hs

theorem zero_preserves_null {U : Opens (PointedMonoidSheaf.space ℤ)}
    (s : Multiset (integerLine.Sections U)) (hs : integerLine.Null s) :
    integerLine.Null (s.map ((Line.zeroHom integerLine integerLine).hom.app (op U))) :=
  Line.map_null _ hs

/-- The empty/trivial coefficient object is admitted by the same interface. -/
example (s : Multiset ((Line.free (BandSpace.affineEnrichment (ZMod 1)).sheaf).Sections ⊤)) :
    (Line.free (BandSpace.affineEnrichment (ZMod 1)).sheaf).Null s := by
  apply (Line.free_null_iff s).mpr
  exact (BandCat.null_iff_iso (BandScheme.globalIso (ZMod 1)) s).mpr
    (BandScheme.null_of_subsingleton _)

example (a : (ZMod 6)ˣ) (s : Multiset (ZMod 6)) :
    IsNull (s.map (fun x => (a : ZMod 6) * x)) ↔ IsNull s := unit_null_iff a s

open FusionCounterexample in
/-- Exact nonfusion survives passage to global sections of the free line. -/
theorem free_nonfusion :
    let O := (BandSpace.affineEnrichment Carrier).sheaf
    let t := positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0
    ¬ (Line.free O).Null (t.map (BandScheme.globalIso Carrier).inv) := by
  dsimp only
  rw [Line.free_null_iff]
  intro h
  exact four_not_null ((BandCat.null_iff_iso (BandScheme.globalIso Carrier).symm _).mpr h)

/-- Recovery retains the zero map on an arbitrary genuine two-open cover. -/
example {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L M : Action.{u,u,u} O)
    (U V : Opens X) (h : U ⊔ V = ⊤) :
    let cover : ULift.{u} Bool → Opens X := fun b => if b.down then U else V
    ∃ hc : ∀ x : X, ∃ b, x ∈ cover b,
      LocalHom.glue (fun b => (Action.Hom.zero L M).local (cover b))
        (fun _ _ _ _ _ _ => rfl) hc = Action.Hom.zero L M := by
  dsimp only
  have hc : ∀ x : X, ∃ b : ULift.{u} Bool, x ∈ (if b.down then U else V) := by
    intro x
    have hx : x ∈ U ⊔ V := h.symm ▸ trivial
    rcases hx with hx | hx
    · exact ⟨⟨true⟩, hx⟩
    · exact ⟨⟨false⟩, hx⟩
  exact ⟨hc, LocalHom.recover hc _⟩

/-- The balanced extension is valid for a noninvertible scalar multiplier. -/
example (U : Opens (PointedMonoidSheaf.space ℤ))
    (a b : integerScalars.1.obj (Opposite.op U)) :
    (integerLine.tensorUnitMap).hom.app (op U)
      (Line.tensorPair integerLine integerLine U a b) = a * b :=
  Line.tensorLift_pair integerLine integerLine _ U a b

/-- In particular the tensor target may be an arbitrary pointed action sheaf. -/
example {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L M : Line O)
    (N : Action.{u,u,u} O) (b : Pairing L.action M.action N) :
    ∃! f : (L.tensor M).action ⟶ N,
      ∀ U x y, f.hom.app (op U) (L.tensorPair M U x y) = b.app U x y := by
  refine ⟨L.tensorLift M b, L.tensorLift_pair M b, ?_⟩
  intro f hf
  exact L.tensor_hom_ext M (fun U x y => (hf U x y).trans
    (L.tensorLift_pair M b U x y).symm)

/-- Evaluation cancels inverse transition units and computes multiplication
in every local frame, even when neither factor has a global frame. -/
example {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u}
    {U : ι → Opens X} (d : Cocycle O U) (cover : ∀ x : X, ∃ i, x ∈ U i)
    (i : ι) (V : Opens X) (hi : V ≤ U i) (a b : O.1.obj (op V)) :
    (d.inverseProductIso cover).hom.hom.app (op V)
      (d.pair d.inverse V (d.inFrame i V hi a) (d.inverse.inFrame i V hi b)) = a * b :=
  d.inverseProductIso_pair cover i V hi a b

/-- The additional null target laws are inhabited by every intrinsic line. -/
example {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} (L M N : Line O)
    (b : Pairing L.action M.action N.action) {U : Opens X}
    (s : Multiset ((L.tensor M).Sections U)) (hs : (L.tensor M).Null s) :
    N.Null (s.map ((L.tensorLift M b).hom.app (op U))) :=
  Line.map_null_action N.nullCompatible (L.tensorLift M b) hs

/-- Reassociation of three integer-line sections retains the product 2*3*5. -/
example :
    integerLine.tensorLeftUnit.hom.hom.app (op ⊤)
      ((Line.tensorMap integerLine (integerLine.tensor integerLine) (𝟙 integerLine)
        integerLine.tensorLeftUnit.hom).hom.app (op ⊤)
        ((Line.tensorAssociator integerLine integerLine integerLine).hom.hom.app (op ⊤)
          ((integerLine.tensor integerLine).tensorPair integerLine ⊤
            (integerLine.tensorPair integerLine ⊤
              (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) (PointedMonoidSheaf.sectionOf ℤ ⊤ 3))
            (PointedMonoidSheaf.sectionOf ℤ ⊤ 5)))) = PointedMonoidSheaf.sectionOf ℤ ⊤ 30 := by
  rw [Line.tensorAssociator_pair, Line.tensorMap_pair]
  dsimp only [integerLine]
  rw [Line.tensorLeftUnit_pair, Line.tensorLeftUnit_pair]
  change PointedMonoidSheaf.sectionOf ℤ ⊤ 2 *
    (PointedMonoidSheaf.sectionOf ℤ ⊤ 3 * PointedMonoidSheaf.sectionOf ℤ ⊤ 5) = _
  apply (PointedMonoidSheaf.globalEquiv ℤ).injective
  rw [map_mul, map_mul]
  rw [PointedMonoidSheaf.globalEquiv_sectionOf, PointedMonoidSheaf.globalEquiv_sectionOf,
    PointedMonoidSheaf.globalEquiv_sectionOf, PointedMonoidSheaf.globalEquiv_sectionOf]
  norm_num

/-- Naturality includes both nonunit and zero endomorphisms. -/
example :
    Line.tensorMap (integerLine.tensor integerLine) integerLine
      (Line.tensorMap integerLine integerLine twice (Line.zeroHom integerLine integerLine)) twice ≫
        (Line.tensorAssociator integerLine integerLine integerLine).hom =
    (Line.tensorAssociator integerLine integerLine integerLine).hom ≫
      Line.tensorMap integerLine (integerLine.tensor integerLine) twice
        (Line.tensorMap integerLine integerLine (Line.zeroHom integerLine integerLine) twice) :=
  Line.tensorAssociator_naturality integerLine integerLine integerLine twice
    (Line.zeroHom integerLine integerLine) twice

def modTwo : Hom ℤ (ZMod 2) := Hom.ofRingHom (Int.castRingHom (ZMod 2))
def modTwoScalars : ScalarMap integerScalars (BandSpace.affineEnrichment (ZMod 2)).sheaf :=
  ScalarMap.ofSpaceMap (BandScheme.specMap modTwo)

/-- The constructed geometric section map changes support under reduction. -/
theorem pulled_two_zero :
    integerLine.pullbackSection modTwoScalars ⊤ (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) =
      (integerLine.pullback modTwoScalars).action.zero ⊤ := by
  have hscalar : modTwoScalars.app (U := ⊤) le_rfl (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) = 0 := by
    rw [modTwoScalars.app_self]
    change PointedMonoidSheaf.sectionMap modTwo.toMonoidWithZeroHom ⊤
      (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) = 0
    rw [PointedMonoidSheaf.sectionMap_sectionOf]
    change PointedMonoidSheaf.sectionOf (ZMod 2) ⊤ 0 = 0
    exact map_zero (PointedMonoidSheaf.sectionOf (ZMod 2) ⊤)
  have hh := (integerLine.pullUnit modTwoScalars).map_smul ⊤
    (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) (1 : integerScalars.1.obj (op ⊤))
  change integerLine.pullbackSection modTwoScalars ⊤ (PointedMonoidSheaf.sectionOf ℤ ⊤ 2 * (1 : PointedMonoidSheaf.Sections ℤ ⊤)) = _ at hh
  rw [mul_one, hscalar, Action.zero_smul] at hh
  exact hh

/-- Reduction does not kill the distinguished unit section. -/
theorem pulled_one_ne_zero :
    integerLine.pullbackSection modTwoScalars ⊤ (1 : integerScalars.1.obj (op ⊤)) ≠
      (integerLine.pullback modTwoScalars).action.zero ⊤ := by
  intro h
  let g := integerLine.pullbackLift modTwoScalars modTwoScalars.scalarSemilinear
  have hh := congrArg (fun s => g.hom.app (op ⊤) s) h
  rw [g.map_zero] at hh
  have hg := integerLine.pullbackLift_section modTwoScalars modTwoScalars.scalarSemilinear ⊤
    (1 : integerScalars.1.obj (op ⊤))
  change g.hom.app (op ⊤) _ = modTwoScalars.app (U := ⊤) le_rfl (1 : integerScalars.1.obj (op ⊤)) at hg
  rw [hg, (modTwoScalars.app (U := ⊤) le_rfl).map_one] at hh
  have hc := congrArg (PointedMonoidSheaf.globalEquiv (ZMod 2)) hh
  change (PointedMonoidSheaf.globalEquiv (ZMod 2)) 1 = (PointedMonoidSheaf.globalEquiv (ZMod 2)) 0 at hc
  rw [map_one, map_zero] at hc
  exact one_ne_zero hc

def integerPair (b : Bool) : integerLine.Sections ⊤ :=
  if b then (1 : integerScalars.1.obj (op ⊤)) else PointedMonoidSheaf.sectionOf ℤ ⊤ 2

theorem integerPair_generates : integerLine.Generates integerPair := by
  intro x
  refine ⟨true, ⊤, le_rfl, trivial, regularFrame integerScalars ⊤, ?_⟩
  change (1 : integerScalars.1.obj (op ⊤)) = integerLine.action.restrict le_rfl (integerPair true)
  rw [Action.restrict_refl]
  rfl

/-- The pair stays generating under the actual scalar-changing pullback,
although the preceding control proves that its second section vanishes. -/
theorem modTwo_pair_generates :
    (integerLine.pullback modTwoScalars).Generates
      (fun b => integerLine.pullbackSection modTwoScalars ⊤ (integerPair b)) :=
  integerLine.pullback_generates modTwoScalars integerPair integerPair_generates

def twiceAction : integerLine.action ⟶ integerLine.action := twice

/-- Recovery commutes with the noninvertible multiplier on every cover. -/
example {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ)) :
    twiceAction ≫ OpenActionData.globalToDescent (U := U) integerLine.action =
      OpenActionData.globalToDescent integerLine.action ≫
        (OpenActionData.globalMap twiceAction).map :=
  OpenActionData.globalToDescent_naturality twiceAction

def nilpotentScalars := (BandSpace.affineEnrichment (ZMod 4)).sheaf
def nilpotentLine : Line nilpotentScalars := Line.free nilpotentScalars
def nilpotentOpen := PointedMonoidSheaf.principalOpen (ZMod 4) 2

theorem nilpotentOpen_empty : nilpotentOpen = ⊥ := by
  apply Opens.ext
  exact PointedMonoidSpectrum.basicOpen_eq_empty_of_nilpotent
    (show (2 : ZMod 4) ^ 2 = 0 by decide)

/-- The nilpotent scalar is nonzero before restriction. -/
theorem nilpotent_section_nonzero :
    PointedMonoidSheaf.sectionOf (ZMod 4) ⊤ 2 ≠ nilpotentLine.action.zero ⊤ := by
  intro h
  have hh := congrArg (PointedMonoidSheaf.globalEquiv (ZMod 4)) h
  change (PointedMonoidSheaf.globalEquiv (ZMod 4))
    (PointedMonoidSheaf.sectionOf (ZMod 4) ⊤ 2) =
      (PointedMonoidSheaf.globalEquiv (ZMod 4)) 0 at hh
  rw [PointedMonoidSheaf.globalEquiv_sectionOf, map_zero] at hh
  exact (by decide : (2 : ZMod 4) ≠ 0) hh

/-- Its actual sheaf restriction to the nilpotent principal open is zero. -/
theorem nilpotent_restriction_zero :
    nilpotentLine.action.restrict (show nilpotentOpen ≤ ⊤ from le_top)
      (PointedMonoidSheaf.sectionOf (ZMod 4) ⊤ 2) =
        nilpotentLine.action.zero nilpotentOpen := by
  have : Subsingleton (PointedMonoidSheaf.Sections (ZMod 4) nilpotentOpen) := by
    rw [nilpotentOpen_empty]
    infer_instance
  exact @Subsingleton.elim (PointedMonoidSheaf.Sections (ZMod 4) nilpotentOpen) this _ _

/-- Descent of the native restrictions recovers the noninvertible map itself. -/
example {ι : Type} {U : ι → Opens (PointedMonoidSheaf.space ℤ)}
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    (NativeOpenActionData.restrictionHomEquiv integerLine.action integerLine.action cover).symm
      (NativeOpenActionData.Hom.ofAmbient (NativeOpenActionData.globalMap twiceAction)) = twiceAction := by
  rw [← NativeOpenActionData.restrictionHomEquiv_apply cover twiceAction]
  exact Equiv.symm_apply_apply _ _

/-- Actual native object descent preserves and reflects every finite null sum. -/
example {ι : Type} {U : ι → Opens (PointedMonoidSheaf.space ℤ)}
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i)
    (W : Opens (PointedMonoidSheaf.space ℤ)) (s : Multiset (integerLine.Sections W)) :
    integerLine.Null s ↔
      ((NativeOpenActionData.ofGlobal (U := U) integerLine.action).line cover
        (NativeOpenActionData.ofGlobal_regular integerLine)).Null
          (s.map ((NativeOpenActionData.globalLineRecovery integerLine cover).hom.hom.app (op W))) :=
  Line.null_iff_iso (NativeOpenActionData.globalLineRecovery integerLine cover) s

/-- Refining a cover by all pairwise intersections preserves the glued action
and recovers the original local section on each refined chart. -/
example {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens X} (d : OpenActionData O U)
    (cover : ∀ x : X, ∃ i, x ∈ U i) :
    let V : ι × ι → Opens X := fun p => U p.1 ⊓ U p.2
    ∃ e : d.action ≅ (d.refine V Prod.fst (fun _ => inf_le_left)).action,
      ∀ p W (h : W ≤ V p) (s : d.Carrier W),
        ((d.refine V Prod.fst (fun _ => inf_le_left)).projection p).app W h
          (e.hom.hom.app (op W) s) =
            (d.projection p.1).app W (h.trans inf_le_left) s := by
  dsimp only
  have hc : ∀ x : X, ∃ p : ι × ι, x ∈ U p.1 ⊓ U p.2 := by
    intro x
    obtain ⟨i, hi⟩ := cover x
    exact ⟨(i, i), hi, hi⟩
  refine ⟨d.refinementIso (fun p : ι × ι => U p.1 ⊓ U p.2) Prod.fst
    (fun _ => inf_le_left) hc, ?_⟩
  intro p W h s
  exact d.refinement_projection _ _ _ p W h s

open FusionCounterexample in
/-- The actual native/display section comparison does not fuse an
independently rejected null sum. -/
theorem native_display_nonfusion :
    let O := (BandSpace.affineEnrichment Carrier).sheaf
    let L := Line.free O
    let t := (positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0).map
      (BandScheme.globalIso Carrier).inv
    ¬ (L.onOpen (⊤ : Opens (PointedMonoidSheaf.space Carrier)).isOpenEmbedding).Null
      (t.map (L.action.displayEquiv ⊤ ⊤ ⟨homOfLE le_rfl⟩).symm) := by
  dsimp only
  rw [Line.null_displayEquiv_symm_iff]
  exact free_nonfusion

/-- Native/display recovery retains multiplication by two on every
supported open, with no unit hypothesis. -/
example (U W : Opens (PointedMonoidSheaf.space ℤ))
    (h : (SquareKit.SheafOpenCoverDescent.openSheaf U).obj.obj (op W))
    (s : (integerLine.action.onOpen U.isOpenEmbedding).Sections ((Opens.map U.inclusion').obj W)) :
    twiceAction.hom.app (op W) (integerLine.action.displayValue U W h s) =
      integerLine.action.displayValue U W h
        ((twiceAction.onOpen U.isOpenEmbedding).hom.app (op ((Opens.map U.inclusion').obj W)) s) :=
  Action.Hom.displayValue twiceAction U W h s

/-- Native tensor comparison retains the independently computed product 2*3. -/
example (U : Opens (PointedMonoidSheaf.space ℤ))
    (V : Opens ((Opens.toTopCat (PointedMonoidSheaf.space ℤ)).obj U)) :
    ((integerLine.tensorLeftUnit.hom).onOpen U.isOpenEmbedding).hom.app (op V)
      ((integerLine.tensorOnOpenIso integerLine U.isOpenEmbedding).hom.hom.app (op V)
        ((integerLine.onOpen U.isOpenEmbedding).tensorPair (integerLine.onOpen U.isOpenEmbedding) V
          (PointedMonoidSheaf.sectionOf ℤ (U.isOpenEmbedding.functor.obj V) 2)
          (PointedMonoidSheaf.sectionOf ℤ (U.isOpenEmbedding.functor.obj V) 3))) =
      PointedMonoidSheaf.sectionOf ℤ (U.isOpenEmbedding.functor.obj V) 6 := by
  rw [Line.tensorOnOpenIso_pair]
  change integerLine.tensorUnitMap.hom.app (op (U.isOpenEmbedding.functor.obj V))
    (integerLine.tensorPair integerLine (U.isOpenEmbedding.functor.obj V) _ _) = _
  rw [Line.tensorUnitMap]
  refine ((Line.free integerScalars).tensorLift_pair integerLine integerLine.scalarPairing
    (U.isOpenEmbedding.functor.obj V)
    (PointedMonoidSheaf.sectionOf ℤ _ 2) (PointedMonoidSheaf.sectionOf ℤ _ 3)).trans ?_
  change PointedMonoidSheaf.sectionOf ℤ _ 2 * PointedMonoidSheaf.sectionOf ℤ _ 3 = _
  rw [← map_mul]
  rfl

/-- Native tensor naturality includes both zero and nonunit maps. -/
example (U : Opens (PointedMonoidSheaf.space ℤ)) :
    (integerLine.onOpen U.isOpenEmbedding).tensorMap (integerLine.onOpen U.isOpenEmbedding)
      (twice.onOpen U.isOpenEmbedding) ((Line.zeroHom integerLine integerLine).onOpen U.isOpenEmbedding) ≫
        (integerLine.tensorOnOpenIso integerLine U.isOpenEmbedding).hom =
    (integerLine.tensorOnOpenIso integerLine U.isOpenEmbedding).hom ≫
      (integerLine.tensorMap integerLine twice (Line.zeroHom integerLine integerLine)).onOpen U.isOpenEmbedding :=
  integerLine.tensorOnOpenIso_naturality integerLine U.isOpenEmbedding twice (Line.zeroHom integerLine integerLine)

/-- Actual open base change retains vanishing caused by geometric reduction. -/
example (U : Opens (PointedMonoidSheaf.space ℤ))
    (V : Opens (TopCat.of (modTwoScalars.pre U))) :
    (integerLine.pullbackOpenBaseChange modTwoScalars U).hom.hom.app (op V)
      ((integerLine.pullback modTwoScalars).action.restrict le_top
        (integerLine.pullbackSection modTwoScalars ⊤ (PointedMonoidSheaf.sectionOf ℤ ⊤ 2))) =
      ((integerLine.onOpen U.isOpenEmbedding).pullback (modTwoScalars.onOpen U)).action.zero V := by
  rw [pulled_two_zero]
  exact (congrArg ((integerLine.pullbackOpenBaseChange modTwoScalars U).hom.hom.app (op V))
    ((integerLine.pullback modTwoScalars).action.restrict_zero
      (homOfLE (show (modTwoScalars.pre U).isOpenEmbedding.functor.obj V ≤ ⊤ from le_top)))).trans
      ((integerLine.pullbackOpenBaseChange modTwoScalars U).hom.map_zero V)

/-- Geometric base change commutes with the actual nonunit multiplier. -/
example (U : Opens (PointedMonoidSheaf.space ℤ)) :
    (integerLine.pullbackMap modTwoScalars twice).onOpen (modTwoScalars.pre U).isOpenEmbedding ≫
        (integerLine.pullbackOpenBaseChange modTwoScalars U).hom =
      (integerLine.pullbackOpenBaseChange modTwoScalars U).hom ≫
        (integerLine.onOpen U.isOpenEmbedding).pullbackMap (modTwoScalars.onOpen U)
          (twice.onOpen U.isOpenEmbedding) :=
  integerLine.pullbackOpenBaseChange_naturality modTwoScalars U twice

/-- The section formula itself sees reduction of 2 after restriction to any source open. -/
example (U : Opens (PointedMonoidSheaf.space ℤ)) (V : Opens (TopCat.of U)) :
    (integerLine.pullbackOpenBaseChange modTwoScalars U).inv.hom.app
      (op ((modTwoScalars.onOpen U).pre V))
      ((integerLine.onOpen U.isOpenEmbedding).pullbackSection (modTwoScalars.onOpen U) V
        (integerLine.action.restrict le_top (PointedMonoidSheaf.sectionOf ℤ ⊤ 2))) =
    ((integerLine.pullback modTwoScalars).onOpen (modTwoScalars.pre U).isOpenEmbedding).action.zero
      ((modTwoScalars.onOpen U).pre V) := by
  let W := U.isOpenEmbedding.functor.obj V
  let Q := integerLine.pullback modTwoScalars
  have hn := (integerLine.pullUnit modTwoScalars).naturality (show W ≤ ⊤ from le_top)
    (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)
  have hz : integerLine.pullbackSection modTwoScalars W
      (integerLine.action.restrict le_top (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)) =
      Q.action.zero (modTwoScalars.pre W) :=
    hn.symm.trans ((congrArg (Q.action.restrict (modTwoScalars.pre_mono (show W ≤ ⊤ from le_top)))
      pulled_two_zero).trans (Q.action.restrict_zero
        (homOfLE (modTwoScalars.pre_mono (show W ≤ ⊤ from le_top)))))
  refine (integerLine.pullbackOpenBaseChange_inv_section modTwoScalars U V
    (integerLine.action.restrict le_top (PointedMonoidSheaf.sectionOf ℤ ⊤ 2))).trans ?_
  exact (congrArg (Q.action.restrict (modTwoScalars.onOpen_image_le U V)) hz).trans
    (Q.action.restrict_zero (homOfLE (modTwoScalars.onOpen_image_le U V)))

/-- Categorical native descent composes the actual nonunit multiplier twice. -/
example {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i)
    (i : ι) (V : Opens (TopCat.of (U i))) :
    ((((NativeOpenActionData.lineRestrictionFunctor cover).map twice ≫
      (NativeOpenActionData.lineRestrictionFunctor cover).map twice).hom).localMap i).hom.app (op V)
      (PointedMonoidSheaf.sectionOf ℤ ((U i).isOpenEmbedding.functor.obj V) 3) =
    PointedMonoidSheaf.sectionOf ℤ ((U i).isOpenEmbedding.functor.obj V) 12 := by
  change ((((NativeOpenActionData.lineRestrictionFunctor cover).map twice).hom ≫
    ((NativeOpenActionData.lineRestrictionFunctor cover).map twice).hom).localMap i).hom.app _ _ = _
  rw [NativeOpenActionData.compose_local, NativeOpenActionData.lineRestrictionFunctor_map_local]
  let W := (U i).isOpenEmbedding.functor.obj V
  change PointedMonoidSheaf.restrict ℤ (homOfLE (show W ≤ ⊤ from le_top))
      (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) *
    (PointedMonoidSheaf.restrict ℤ (homOfLE (show W ≤ ⊤ from le_top))
      (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) * PointedMonoidSheaf.sectionOf ℤ W 3) =
    PointedMonoidSheaf.sectionOf ℤ W 12
  rw [PointedMonoidSheaf.restrict_sectionOf, ← map_mul, ← map_mul]
  rfl

/-- Native categorical restriction retains the noninvertibility of multiplication by two. -/
theorem native_twice_not_isIso {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    ¬ IsIso ((NativeOpenActionData.lineRestrictionFunctor cover).map twice) := by
  intro h
  have : IsIso ((NativeOpenActionData.lineDescentEquivalence cover).inverse.map twice) := h
  have : IsIso twice :=
    (NativeOpenActionData.lineDescentEquivalence cover).fullyFaithfulInverse.isIso_of_isIso_map twice
  let e := asIso twice
  apply twice_not_bijective
  constructor
  · intro x y hxy
    have hx := congrArg (fun a : integerLine ⟶ integerLine => a.hom.app (op ⊤) x) e.hom_inv_id
    have hy := congrArg (fun a : integerLine ⟶ integerLine => a.hom.app (op ⊤) y) e.hom_inv_id
    exact hx.symm.trans ((congrArg (e.inv.hom.app (op ⊤)) hxy).trans hy)
  · intro y
    exact ⟨e.inv.hom.app (op ⊤) y,
      congrArg (fun a : integerLine ⟶ integerLine => a.hom.app (op ⊤) y) e.inv_hom_id⟩

/-- Every native change of presentation still detects the nonunit multiplier. -/
theorem transported_twice_not_isIso {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i)
    (A : ∀ i, Action.{0,0,0} (BandScalarSheaf.onOpen (U i).isOpenEmbedding integerScalars))
    (e : ∀ i, (integerLine.action.onOpen (U i).isOpenEmbedding) ≅ A i) :
    ¬ IsIso (NativeOpenActionData.transportMap A A e e
      ((NativeOpenActionData.restrictionFunctor cover).map twiceAction)) := by
  intro h
  have hi := (NativeOpenActionData.transportMap_isIso_iff
    (d := NativeOpenActionData.ofGlobal (U := U) integerLine.action)
    (c := NativeOpenActionData.ofGlobal (U := U) integerLine.action) A A e e
    ((NativeOpenActionData.restrictionFunctor cover).map twiceAction)).mp h
  have : IsIso ((NativeOpenActionData.descentEquivalence cover).inverse.map twiceAction) := hi
  have : IsIso twiceAction :=
    (NativeOpenActionData.descentEquivalence cover).fullyFaithfulInverse.isIso_of_isIso_map twiceAction
  let k := asIso twiceAction
  apply twice_not_bijective
  constructor
  · intro x y hxy
    have hx := congrArg (fun a : integerLine.action ⟶ integerLine.action => a.hom.app (op ⊤) x) k.hom_inv_id
    have hy := congrArg (fun a : integerLine.action ⟶ integerLine.action => a.hom.app (op ⊤) y) k.hom_inv_id
    exact hx.symm.trans ((congrArg (k.inv.hom.app (op ⊤)) hxy).trans hy)
  · intro y
    exact ⟨k.inv.hom.app (op ⊤) y,
      congrArg (fun a : integerLine.action ⟶ integerLine.action => a.hom.app (op ⊤) y) k.inv_hom_id⟩

def integerNativeData {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    NativeOpenActionData.LineData integerScalars U :=
  (NativeOpenActionData.lineRestrictionFunctor cover).obj integerLine

/-- The full section assertion for a native tensor map with zero second factor. -/
def NativeTensorZero {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens X} (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e d' e' : NativeOpenActionData.LineData O U} (a : d ⟶ d') (b : e ⟶ e') : Prop :=
  ∀ (i : ι) (V : Opens (TopCat.of (U i)))
    (x : (d.obj.localLine d.property i).Sections V) (y : (e.obj.localLine e.property i).Sections V),
    ((NativeOpenActionData.tensorDataMap cover a b).localMap i).hom.app (op V)
      ((d.obj.localLine d.property i).tensorPair (e.obj.localLine e.property i) V x y) =
    (NativeOpenActionData.tensorLocalLine d' e' i).action.zero V

theorem nativeTensorZero_of_zero {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens X} (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e d' e' : NativeOpenActionData.LineData O U} (a : d ⟶ d') (b : e ⟶ e')
    (hb : ∀ i V y, (b.hom.localMap i).hom.app (op V) y = (e'.obj.localAction i).zero V) :
    NativeTensorZero cover a b := by
  intro i V x y
  have h := NativeOpenActionData.tensorDataMap_local cover a b i
  refine (congrArg (fun f : NativeOpenActionData.tensorLocalLine d e i ⟶ NativeOpenActionData.tensorLocalLine d' e' i =>
    f.hom.app (op V) ((d.obj.localLine d.property i).tensorPair
      (e.obj.localLine e.property i) V x y)) h).trans ?_
  refine ((d.obj.localLine d.property i).tensorMap_pair (e.obj.localLine e.property i)
    (L' := d'.obj.localLine d'.property i) (M' := e'.obj.localLine e'.property i)
    (a.hom.localMap i) (b.hom.localMap i) V x y).trans ?_
  exact (congrArg ((d'.obj.localLine d'.property i).tensorPair (e'.obj.localLine e'.property i) V
    ((a.hom.localMap i).hom.app (op V) x)) (hb i V y)).trans
    (((d'.obj.localLine d'.property i).tensorPairing (e'.obj.localLine e'.property i)).zero_right V _)

/-- Native tensor descent retains a nonunit map tensored with the zero map. -/
example {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    NativeTensorZero cover (d := integerNativeData U cover) (e := integerNativeData U cover)
      (d' := integerNativeData U cover) (e' := integerNativeData U cover)
      ((NativeOpenActionData.lineRestrictionFunctor cover).map twice)
      ((NativeOpenActionData.lineRestrictionFunctor cover).map (Line.zeroHom integerLine integerLine)) :=
  nativeTensorZero_of_zero cover _ _ (fun _ _ _ => rfl)

/-- Geometric pullback recovered through the actual native local lines. -/
def modTwoNativeRecovery {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    integerLine.pullback modTwoScalars ≅
      (NativeOpenActionData.lineDescentFunctor (NativeOpenActionData.pullback_cover cover modTwoScalars)).obj
        (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover)) :=
  integerLine.pullbackIso modTwoScalars (NativeOpenActionData.globalLineRecovery integerLine cover) ≪≫
    NativeOpenActionData.pullbackDescentIso cover modTwoScalars (integerNativeData U cover)

example {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    (modTwoNativeRecovery U cover).hom.hom.app (op ⊤)
      (integerLine.pullbackSection modTwoScalars ⊤ (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)) =
    ((NativeOpenActionData.lineDescentFunctor (NativeOpenActionData.pullback_cover cover modTwoScalars)).obj
      (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover))).action.zero ⊤ :=
  (congrArg ((modTwoNativeRecovery U cover).hom.hom.app (op ⊤)) pulled_two_zero).trans
    ((modTwoNativeRecovery U cover).hom.map_zero ⊤)

example {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    (modTwoNativeRecovery U cover).hom.hom.app (op ⊤)
      (integerLine.pullbackSection modTwoScalars ⊤ (1 : integerScalars.1.obj (op ⊤))) ≠
    ((NativeOpenActionData.lineDescentFunctor (NativeOpenActionData.pullback_cover cover modTwoScalars)).obj
      (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover))).action.zero ⊤ := by
  intro h
  have hh := congrArg ((modTwoNativeRecovery U cover).inv.hom.app (op ⊤)) h
  have hc := congrArg (fun a : integerLine.pullback modTwoScalars ⟶ integerLine.pullback modTwoScalars =>
    a.hom.app (op ⊤) (integerLine.pullbackSection modTwoScalars ⊤ (1 : integerScalars.1.obj (op ⊤))))
    (modTwoNativeRecovery U cover).hom_inv_id
  exact pulled_one_ne_zero (hc.symm.trans (hh.trans ((modTwoNativeRecovery U cover).inv.map_zero ⊤)))

/-- Identity before reduction agrees with the actual native composite comparison. -/
example {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    (NativeOpenActionData.pullbackDataFunctor cover modTwoScalars).map
      ((NativeOpenActionData.pullbackDataId cover).hom.app (integerNativeData U cover)) =
    (NativeOpenActionData.pullbackDataComp cover (ScalarMap.id integerScalars) modTwoScalars).hom.app
      (integerNativeData U cover) :=
  NativeOpenActionData.pullbackData_left_identity cover modTwoScalars (integerNativeData U cover)

example {ι κ : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (V : κ → Opens (PointedMonoidSheaf.space ℤ)) (r : κ → ι) (hV : ∀ j, V j ≤ U (r j))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i)
    (coverV : ∀ x : PointedMonoidSheaf.space ℤ, ∃ j, x ∈ V j) :
    ¬ IsIso ((NativeOpenActionData.refinementFunctor V r hV cover coverV).map
      ((NativeOpenActionData.lineRestrictionFunctor cover).map twice)) := by
  intro h
  exact native_twice_not_isIso U cover
    ((NativeOpenActionData.refinementMap_isIso_iff V r hV cover coverV _).mp h)
end Examples.BandLine



namespace Examples.BandLine
variable {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i)
theorem modTwoNativeRecovery_section (W : Opens (PointedMonoidSheaf.space ℤ)) (s : integerLine.Sections W) :
    (modTwoNativeRecovery U cover).hom.hom.app (op (modTwoScalars.pre W))
      (integerLine.pullbackSection modTwoScalars W s) =
    (NativeOpenActionData.pullbackDataUnit cover modTwoScalars (integerNativeData U cover)).app W
      ((NativeOpenActionData.globalLineRecovery integerLine cover).hom.hom.app (op W) s) :=
  congrArg ((NativeOpenActionData.pullbackDescentIso cover modTwoScalars (integerNativeData U cover)).hom.hom.app
      (op (modTwoScalars.pre W)))
    (integerLine.pullbackMap_section modTwoScalars (NativeOpenActionData.globalLineRecovery integerLine cover).hom W s)
theorem modTwoNativeUnit_two_zero :
    (NativeOpenActionData.pullbackDataUnit cover modTwoScalars (integerNativeData U cover)).app ⊤
      ((NativeOpenActionData.globalLineRecovery integerLine cover).hom.hom.app (op ⊤)
        (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)) =
    ((NativeOpenActionData.lineDescentFunctor (NativeOpenActionData.pullback_cover cover modTwoScalars)).obj
      (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover))).action.zero ⊤ := by
  rw [← modTwoNativeRecovery_section, pulled_two_zero]
  exact (modTwoNativeRecovery U cover).hom.map_zero ⊤
end Examples.BandLine
namespace Examples.BandLine
variable {ι κ : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (V : κ → Opens (PointedMonoidSheaf.space ℤ)) (r : κ → ι) (hV : ∀ j, V j ≤ U (r j))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i)
    (coverV : ∀ x : PointedMonoidSheaf.space ℤ, ∃ j, x ∈ V j)
def modTwoRefinementRoute :=
  ((NativeOpenActionData.pullbackDataUnit coverV modTwoScalars
    (NativeOpenActionData.refinementLineData V r hV cover (integerNativeData U cover))).precomp
      (NativeOpenActionData.refinementDescentIso V r hV cover coverV (integerNativeData U cover)).hom).postcomp
      ((NativeOpenActionData.lineDescentFunctor (NativeOpenActionData.pullback_cover coverV modTwoScalars)).map
        (NativeOpenActionData.refinementPullback modTwoScalars V r hV cover coverV (integerNativeData U cover)).hom)
theorem modTwoRefinementRoute_two_zero :
    (modTwoRefinementRoute U V r hV cover coverV).app ⊤
      ((NativeOpenActionData.globalLineRecovery integerLine cover).hom.hom.app (op ⊤)
        (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)) =
    ((NativeOpenActionData.lineDescentFunctor (NativeOpenActionData.pullback_cover coverV modTwoScalars)).obj
      (NativeOpenActionData.refinementLineData (fun j => modTwoScalars.pre (V j)) r
        (fun j => modTwoScalars.pre_mono (hV j)) (NativeOpenActionData.pullback_cover cover modTwoScalars)
        (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover)))).action.zero ⊤ := by
  unfold modTwoRefinementRoute
  rw [NativeOpenActionData.refinementPullback_section]
  change (NativeOpenActionData.refinementDescentIso (fun j => modTwoScalars.pre (V j)) r
    (fun j => modTwoScalars.pre_mono (hV j)) (NativeOpenActionData.pullback_cover cover modTwoScalars)
    (NativeOpenActionData.pullback_cover coverV modTwoScalars)
    (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover))).hom.hom.app (op ⊤) _ = _
  rw [modTwoNativeUnit_two_zero]
  exact (NativeOpenActionData.refinementDescentIso (fun j => modTwoScalars.pre (V j)) r
    (fun j => modTwoScalars.pre_mono (hV j)) (NativeOpenActionData.pullback_cover cover modTwoScalars)
    (NativeOpenActionData.pullback_cover coverV modTwoScalars)
    (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover))).hom.map_zero ⊤
end Examples.BandLine

namespace Examples.BandLine
variable {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i)
theorem modTwoNativeUnit_one_ne_zero :
    (NativeOpenActionData.pullbackDataUnit cover modTwoScalars (integerNativeData U cover)).app ⊤
      ((NativeOpenActionData.globalLineRecovery integerLine cover).hom.hom.app (op ⊤)
        (1 : integerScalars.1.obj (op ⊤))) ≠
    ((NativeOpenActionData.lineDescentFunctor (NativeOpenActionData.pullback_cover cover modTwoScalars)).obj
      (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover))).action.zero ⊤ := by
  rw [← modTwoNativeRecovery_section]
  intro h
  exact pulled_one_ne_zero ((Action.iso_map_eq_zero_iff
    (Line.actionFunctor.mapIso (modTwoNativeRecovery U cover)) ⊤ _).mp h)
end Examples.BandLine
namespace Examples.BandLine
variable {ι κ : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (V : κ → Opens (PointedMonoidSheaf.space ℤ)) (r : κ → ι) (hV : ∀ j, V j ≤ U (r j))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i)
    (coverV : ∀ x : PointedMonoidSheaf.space ℤ, ∃ j, x ∈ V j)
theorem modTwoRefinementRoute_one_ne_zero :
    (modTwoRefinementRoute U V r hV cover coverV).app ⊤
      ((NativeOpenActionData.globalLineRecovery integerLine cover).hom.hom.app (op ⊤)
        (1 : integerScalars.1.obj (op ⊤))) ≠
    ((NativeOpenActionData.lineDescentFunctor (NativeOpenActionData.pullback_cover coverV modTwoScalars)).obj
      (NativeOpenActionData.refinementLineData (fun j => modTwoScalars.pre (V j)) r
        (fun j => modTwoScalars.pre_mono (hV j)) (NativeOpenActionData.pullback_cover cover modTwoScalars)
        (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover)))).action.zero ⊤ := by
  unfold modTwoRefinementRoute
  rw [NativeOpenActionData.refinementPullback_section]
  intro h
  exact modTwoNativeUnit_one_ne_zero U cover ((Action.iso_map_eq_zero_iff
    (Line.actionFunctor.mapIso (NativeOpenActionData.refinementDescentIso
      (fun j => modTwoScalars.pre (V j)) r (fun j => modTwoScalars.pre_mono (hV j))
      (NativeOpenActionData.pullback_cover cover modTwoScalars)
      (NativeOpenActionData.pullback_cover coverV modTwoScalars)
      (NativeOpenActionData.pullbackLineData cover modTwoScalars (integerNativeData U cover)))) ⊤ _).mp h)
end Examples.BandLine

namespace Examples.BandLine
theorem displayed_twice_not_isIso :
    ¬ IsIso ((nativeDisplayActionFunctor integerScalars ⊤).map (twiceAction.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding)) := by
  intro h
  let L := integerLine.action.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding
  let a : L ⟶ L := twiceAction.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding
  have hi := (nativeDisplayAction_isIso_iff integerScalars ⊤ (L := L) (M := L) a).mp h
  let e : L ≅ L := asIso a
  let W := (Opens.map (⊤ : Opens (PointedMonoidSheaf.space ℤ)).inclusion').obj ⊤
  let E := integerLine.action.displayEquiv ⊤ ⊤ ⟨𝟙 _⟩
  let k : (integerLine.action.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding).Sections W ≃
      (integerLine.action.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding).Sections W := {
    toFun := e.hom.hom.app (op W)
    invFun := e.inv.hom.app (op W)
    left_inv s := congrArg (fun a : integerLine.action.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding ⟶
        integerLine.action.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding => a.hom.app (op W) s) e.hom_inv_id
    right_inv s := congrArg (fun a : integerLine.action.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding ⟶
        integerLine.action.onOpen (⊤ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding => a.hom.app (op W) s) e.inv_hom_id }
  have he : (twice.hom.app (op ⊤) : integerLine.Sections ⊤ → integerLine.Sections ⊤) =
      (E.symm.trans (k.trans E) : integerLine.Sections ⊤ → integerLine.Sections ⊤) := by
    funext s
    have hh : twice.hom.app (op ⊤) (E (E.symm s)) = E (k (E.symm s)) :=
      twiceAction.displayValue ⊤ ⊤ ⟨𝟙 _⟩ (E.symm s)
    exact (congrArg (twice.hom.app (op ⊤)) (E.apply_symm_apply s)).symm.trans hh
  apply twice_not_bijective
  rw [he]
  exact (E.symm.trans (k.trans E)).bijective
end Examples.BandLine
namespace Examples.BandLine
example :
    ¬ Nonempty (((regular (BandScalarSheaf.onOpen (⊥ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding integerScalars)).toDisplay
      integerScalars ⊥).display.left.obj.obj (op ⊤)) ∧
    Nonempty (((regular (BandScalarSheaf.onOpen (⊥ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding integerScalars)).openDirectImage
      (⊥ : Opens (PointedMonoidSheaf.space ℤ)).isOpenEmbedding integerScalars).Sections ⊤) := by
  apply Action.display_not_directImage
  intro h
  exact h (show PointedMonoidSpectrum.closedPoint (A := ℤ) ∈ (⊤ : Opens (PointedMonoidSheaf.space ℤ)) from trivial)
end Examples.BandLine

namespace Examples.BandLine
open FusionCounterexample in
theorem relative_display_nonfusion :
    let O := (BandSpace.affineEnrichment Carrier).sheaf
    let L := Line.free O
    let t := ((positive ::ₘ positive ::ₘ positive ::ₘ negative ::ₘ 0).map
      (BandScheme.globalIso Carrier).inv).map (L.action.displayEquiv ⊤ ⊤ ⟨homOfLE le_rfl⟩).symm
    ¬ (nativeDisplayLine O ⊤ (L.onOpen (⊤ : Opens (PointedMonoidSheaf.space Carrier)).isOpenEmbedding)).Null
      (t.map (fun s => ⟨⟨homOfLE le_rfl⟩, s⟩)) := by
  dsimp only
  rw [nativeDisplayLine_null_iff, Multiset.map_map]
  simpa only [Function.comp_def, Multiset.map_id'] using native_display_nonfusion
end Examples.BandLine

namespace Examples.BandLine
theorem display_descent_twice_not_isIso {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    ¬ IsIso ((DisplayOpenActionData.lineDescentEquivalence cover).inverse.map twice) := by
  intro h
  have : IsIso ((DisplayOpenActionData.lineDescentEquivalence cover).inverse.map twice) := h
  have : IsIso twice :=
    (DisplayOpenActionData.lineDescentEquivalence cover).fullyFaithfulInverse.isIso_of_isIso_map twice
  exact native_twice_not_isIso U cover inferInstance
end Examples.BandLine

namespace Examples.BandLine
theorem fixed_site_twice_not_isIso {ι : Type} (U : ι → Opens (PointedMonoidSheaf.space ℤ))
    (cover : ∀ x : PointedMonoidSheaf.space ℤ, ∃ i, x ∈ U i) :
    ¬ IsIso ((DisplayOpenActionData.fixedSiteLineEquivalence cover).inverse.map twice) := by
  intro h
  have : IsIso ((DisplayOpenActionData.fixedSiteLineEquivalence cover).inverse.map twice) := h
  have : IsIso twice :=
    (DisplayOpenActionData.fixedSiteLineEquivalence cover).fullyFaithfulInverse.isIso_of_isIso_map twice
  exact native_twice_not_isIso U cover inferInstance
end Examples.BandLine

namespace Examples.BandLine
theorem free_one_frameLocus {X : TopCat} (O : TopCat.Sheaf BandCat X) :
    (Line.free O).frameLocus (1 : O.1.obj (op ⊤)) = ⊤ := by
  apply ((Line.free O).frameLocus_eq_top_iff _).mpr
  exact ⟨regularFrame O ⊤, rfl⟩
theorem integer_two_frameLocus_ne_top :
    (Line.free (BandSpace.affineEnrichment ℤ).sheaf).frameLocus
      (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) ≠ ⊤ := by
  intro h
  have hs := ((Line.free (BandSpace.affineEnrichment ℤ).sheaf).frameLocus_eq_top_iff _).mp h
  have hu := ((Line.free (BandSpace.affineEnrichment ℤ).sheaf).isFrameSection_iff_unit
    (regularFrame _ ⊤) _).mp hs
  have hg := hu.map (PointedMonoidSheaf.globalEquiv ℤ).toMonoidHom
  change IsUnit (PointedMonoidSheaf.globalEquiv ℤ (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)) at hg
  rw [PointedMonoidSheaf.globalEquiv_sectionOf] at hg
  norm_num [Int.isUnit_iff] at hg
end Examples.BandLine

namespace Examples.BandLine
def integerDualFrame : Frame integerLine.dual.action ⊤ :=
  (regularFrame integerScalars ⊤).mapIso (Line.actionFunctor.mapIso
    (integerLine.dual.tensorLeftUnit.symm ≪≫ integerLine.dualEvaluation).symm)

theorem dual_twice_not_surjective : ¬ Function.Surjective ((Line.dualMap twice).hom.app (op ⊤)) := by
  intro h
  obtain ⟨t, ht⟩ := h (integerDualFrame.equiv ⊤ le_rfl 1)
  change (Line.dualMap (integerLine.scalar (PointedMonoidSheaf.sectionOf ℤ ⊤ 2))).hom.app (op ⊤) t = _ at ht
  rw [Line.dualMap_scalar] at ht
  change (integerLine.dual.action.scalar (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)).hom.app (op ⊤) t = _ at ht
  rw [Action.scalar_top] at ht
  have hc := congrArg (integerDualFrame.equiv ⊤ le_rfl).symm ht
  rw [Frame.symm_smul, Equiv.symm_apply_apply] at hc
  have hu : IsUnit (PointedMonoidSheaf.sectionOf ℤ ⊤ 2) := by
    refine ⟨⟨_, (integerDualFrame.equiv ⊤ le_rfl).symm t, hc, ?_⟩, rfl⟩
    exact (mul_comm _ _).trans hc
  have hg := hu.map (PointedMonoidSheaf.globalEquiv ℤ).toMonoidHom
  change IsUnit (PointedMonoidSheaf.globalEquiv ℤ (PointedMonoidSheaf.sectionOf ℤ ⊤ 2)) at hg
  rw [PointedMonoidSheaf.globalEquiv_sectionOf] at hg
  norm_num [Int.isUnit_iff] at hg
theorem dual_twice_not_isIso : ¬ IsIso (Line.dualMap twice) := by
  intro h
  let e := asIso (Line.dualMap twice)
  apply dual_twice_not_surjective
  intro x
  refine ⟨e.inv.hom.app (op ⊤) x, ?_⟩
  exact congrArg (fun a : integerLine.dual ⟶ integerLine.dual => a.hom.app (op ⊤) x) e.inv_hom_id
end Examples.BandLine

namespace Examples.BandLine
def nonlinearGlobalPermutation : integerLine.Sections ⊤ ≃ integerLine.Sections ⊤ :=
  (PointedMonoidSheaf.globalEquiv ℤ).toEquiv.trans
    ((Equiv.swap (1 : ℤ) 2).trans (PointedMonoidSheaf.globalEquiv ℤ).toEquiv.symm)
theorem nonlinearGlobalPermutation_constant (a : ℤ) :
    nonlinearGlobalPermutation (PointedMonoidSheaf.sectionOf ℤ ⊤ a) =
      PointedMonoidSheaf.sectionOf ℤ ⊤ (Equiv.swap (1 : ℤ) 2 a) := by
  apply (PointedMonoidSheaf.globalEquiv ℤ).injective
  change (PointedMonoidSheaf.globalEquiv ℤ)
    ((PointedMonoidSheaf.globalEquiv ℤ).symm
      (Equiv.swap (1 : ℤ) 2 ((PointedMonoidSheaf.globalEquiv ℤ) (PointedMonoidSheaf.sectionOf ℤ ⊤ a)))) = _
  rw [(PointedMonoidSheaf.globalEquiv ℤ).apply_symm_apply,
    PointedMonoidSheaf.globalEquiv_sectionOf, PointedMonoidSheaf.globalEquiv_sectionOf]
theorem nonlinearGlobalPermutation_zero :
    nonlinearGlobalPermutation (integerLine.action.zero ⊤) = integerLine.action.zero ⊤ := by
  have h := nonlinearGlobalPermutation_constant 0
  norm_num [Equiv.swap_apply_of_ne_of_ne] at h
  change nonlinearGlobalPermutation (0 : PointedMonoidSheaf.Sections ℤ ⊤) =
    (0 : PointedMonoidSheaf.Sections ℤ ⊤)
  simpa only [map_zero] using h

theorem nonlinearGlobalPermutation_not_linear :
    ¬ ∃ f : integerLine ⟶ integerLine,
      ∀ s, f.hom.app (op ⊤) s = nonlinearGlobalPermutation s := by
  rintro ⟨f, hf⟩
  have h := f.map_smul ⊤ (PointedMonoidSheaf.sectionOf ℤ ⊤ 3)
    (PointedMonoidSheaf.sectionOf ℤ ⊤ 1)
  change f.hom.app (op ⊤)
    (PointedMonoidSheaf.sectionOf ℤ ⊤ 3 * PointedMonoidSheaf.sectionOf ℤ ⊤ 1) =
    PointedMonoidSheaf.sectionOf ℤ ⊤ 3 *
      (show PointedMonoidSheaf.Sections ℤ ⊤ from f.hom.app (op ⊤) (PointedMonoidSheaf.sectionOf ℤ ⊤ 1)) at h
  rw [← map_mul, mul_one, hf, hf, nonlinearGlobalPermutation_constant,
    nonlinearGlobalPermutation_constant] at h
  have he := congrArg (PointedMonoidSheaf.globalEquiv ℤ) h
  simp only [map_mul] at he
  norm_num [Equiv.swap_apply_of_ne_of_ne] at he
  have h3 := PointedMonoidSheaf.globalEquiv_sectionOf ℤ (3 : ℤ)
  have h2 := PointedMonoidSheaf.globalEquiv_sectionOf ℤ (2 : ℤ)
  rw [h3, h2] at he
  norm_num at he
end Examples.BandLine
