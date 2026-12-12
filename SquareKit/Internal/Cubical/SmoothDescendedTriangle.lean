import SquareKit.Internal.Cubical.SmoothDescendedAction
import SquareKit.Internal.Cubical.SmoothReflectProducts

/-! Strict computation at points and a triangle relative to all leaves. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory IndexedTree Points Presheaf StageFilling
universe u
variable {K L B : Context.{u}} {A D : Ordinary.{u}} {p : A ⟶ δ K} {q : D ⟶ δ L}
    (P : LocalOperations p) (Q : LocalOperations q)

def Flat.exit := Flat.counit P.patch P.lawful

theorem Flat.exit_over : exit P ≫ p = display p := counit_over _ _
theorem Flat.exit_box : box p ≫ exit P = eval A := rfl

theorem Flat.right_triangle : j (p.app here) ≫ (exit P).app here = 𝟙 _ := by
  have h := constantMode.adjunction.right_triangle_components A
  erw [constant_unit, Category.id_comp] at h
  exact (NatTrans.congr_app (exit_box P) here).trans h

namespace Points
variable {r : B ⟶ K} {F : Composition (delta r)} (hF : F.Lawful)
abbrev imageOps := LocalOperations.trees hF
abbrev unitAction (r : B ⟶ K) :=
  action ((unit_over r).trans (Category.comp_id r).symm)

theorem left_triangle :
    ∃ H : Line (image r) (image r), H.Above (projectionMap r) (Line.const (projectionMap r)) ∧
      H.atEnd false = unitAction r ≫ Flat.exit (imageOps hF) ∧ H.atEnd true = 𝟙 _ ∧
      H.reindex (includeLeaf (delta r)) = Line.const (includeLeaf (delta r)) := by
  have l : unitAction r ≫ Flat.display (projectionMap r) = projectionMap r :=
    (action_over _).trans (Category.comp_id _)
  apply LocalLifting.endomorphism (LocalLifting.leaf _) (imageOps hF).patch (imageOps hF).lawful
  · erw [Category.assoc, Flat.exit_over, l]
  · have e : includeLeaf (delta r) ≫ unitAction r = delta (j r) ≫ Flat.box (projectionMap r) :=
      mapTrees_leaf _
    erw [← Category.assoc, e, Category.assoc, Flat.exit_box]
    exact Flat.raw_eval (includeLeaf (delta r))
end Points
end SquareKit.Cubical.SmoothModes
