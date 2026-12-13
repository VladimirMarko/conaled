import SquareKit.FormalOpen
import SquareKit.SimplicialPresheafKan
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! Both adjoints to restriction of simplicial presheaves, before descent. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.FormalOpen
open CategoryTheory Opposite EuclideanOpen SimplicialPresheaf
universe v

local instance : ordinary.Full := fullyFaithful.full
local instance : ordinary.Faithful := fullyFaithful.faithful

theorem left_unit_iso : IsIso (Kan.adjunction.{0,0,v} ordinary).unit := by
  change IsIso (ordinary.op.lanAdjunction SSet.{v}).unit
  infer_instance

def leftFullyFaithful : (Kan.left.{0,0,v} ordinary).FullyFaithful := by
  letI := left_unit_iso.{v}
  exact (Kan.adjunction ordinary).fullyFaithfulLOfIsIsoUnit

def rightAdjunction : Kan.restrict.{0,0,v} ordinary ⊣ Kan.restrict reduction :=
  restrictAdj SSet

theorem right_counit_iso : IsIso rightAdjunction.{v}.counit := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro F
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro U
  change IsIso (((adj.op.whiskerLeft SSet).counit.app F).app U)
  rw [Adjunction.whiskerLeft_counit_app_app, Adjunction.op_counit_app]
  infer_instance

def rightFullyFaithful : (Kan.restrict.{0,0,v} reduction).FullyFaithful := by
  letI := right_counit_iso.{v}
  exact rightAdjunction.fullyFaithfulROfIsIsoCounit

/-- The inverse unit after extending a representable identifies its values on ordinary charts. -/
def recover (U : Domain) :
    (Kan.restrict.{0,0,v} ordinary).obj (SimplicialPresheaf.repr (ordinary.obj U)) ≅
      SimplicialPresheaf.repr U := by
  letI := left_unit_iso.{v}
  exact ((Kan.restrict ordinary).mapIso (Kan.reprIso ordinary U)).symm ≪≫
    (asIso ((Kan.adjunction ordinary).unit.app _)).symm

end SquareKit.FormalOpen
