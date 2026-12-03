import SquareKit.SmoothEtalePullbackSymmetry
import SquareKit.SmoothActionGroupoid

/-! Native groupoid operations on independent object and arrow carriers.
Algebraic laws are separate from the smooth geometry and use actual composable pairs. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.SmoothNativeGroupoid

structure Operations (O A : Type) where
  source : A → O
  target : A → O
  unit : O → A
  inverse : A → A
  composition : {ab : A × A // target ab.1 = source ab.2} → A

namespace Operations
variable {O A : Type} (G : Operations O A)

def comp (a b : A) (h : G.target a = G.source b) : A := G.composition ⟨(a,b),h⟩

/-- Algebraic laws are equations of native arrows, with no sheaf parameters. -/
class Laws : Prop where
  unit_source : ∀ x, G.source (G.unit x) = x
  unit_target : ∀ x, G.target (G.unit x) = x
  inverse_source : ∀ a, G.source (G.inverse a) = G.target a
  inverse_target : ∀ a, G.target (G.inverse a) = G.source a
  comp_source : ∀ a b h, G.source (G.comp a b h) = G.source a
  comp_target : ∀ a b h, G.target (G.comp a b h) = G.target b
  id_comp : ∀ a, G.comp (G.unit (G.source a)) a (unit_target _) = a
  comp_id : ∀ a, G.comp a (G.unit (G.target a)) (unit_source _).symm = a
  inv_comp : ∀ a, G.comp (G.inverse a) a (inverse_target _) = G.unit (G.target a)
  comp_inv : ∀ a, G.comp a (G.inverse a) (inverse_source _).symm = G.unit (G.source a)
  assoc : ∀ a b c (hab : G.target a = G.source b) (hbc : G.target b = G.source c),
    G.comp (G.comp a b hab) c ((comp_target _ _ _).trans hbc) =
      G.comp a (G.comp b c hbc) (hab.trans (comp_source _ _ _).symm)

/-- A distinct object type permits multiple native groupoids on the same carrier. -/
def Object (_G : Operations O A) : Type := O

def Hom (x y : G.Object) : Type := {a : A // G.source a = x ∧ G.target a = y}

variable [G.Laws]
open CategoryTheory
instance : Groupoid G.Object where
  Hom := G.Hom
  id x := ⟨G.unit x, Laws.unit_source (G := G) x, Laws.unit_target (G := G) x⟩
  comp f g := ⟨G.comp f.val g.val (f.property.2.trans g.property.1.symm),
    (Laws.comp_source (G := G) _ _ _).trans f.property.1, (Laws.comp_target (G := G) _ _ _).trans g.property.2⟩
  id_comp f := by
    apply Subtype.ext
    change G.comp (G.unit _) f.val _ = f.val
    simpa only [← f.property.1] using Laws.id_comp (G := G) f.val
  comp_id f := by
    apply Subtype.ext
    change G.comp f.val (G.unit _) _ = f.val
    simpa only [← f.property.2] using Laws.comp_id (G := G) f.val
  assoc f g h := by
    apply Subtype.ext
    exact Laws.assoc (G := G) f.val g.val h.val _ _
  inv f := ⟨G.inverse f.val, (Laws.inverse_source (G := G) _).trans f.property.2,
    (Laws.inverse_target (G := G) _).trans f.property.1⟩
  inv_comp f := by
    apply Subtype.ext
    change G.comp (G.inverse f.val) f.val _ = G.unit _
    simpa only [← f.property.2] using Laws.inv_comp (G := G) f.val
  comp_inv f := by
    apply Subtype.ext
    change G.comp f.val (G.inverse f.val) _ = G.unit _
    simpa only [← f.property.1] using Laws.comp_inv (G := G) f.val

theorem inverse_involutive : Function.Involutive G.inverse := by
  intro a
  let f : (show G.Object from G.source a) ⟶ (show G.Object from G.target a) := ⟨a,rfl,rfl⟩
  have h : Groupoid.inv (Groupoid.inv f) = f := by
    apply (cancel_mono (Groupoid.inv f)).mp
    exact (Groupoid.inv_comp (Groupoid.inv f)).trans (Groupoid.comp_inv f).symm
  exact congrArg Subtype.val h

section Geometry
open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {n : ℕ}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]

def inverseDiffeomorph (hi : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ G.inverse) :
    Diffeomorph (modelWithCorners n) (modelWithCorners n) A A ∞ where
  toFun := G.inverse
  invFun := G.inverse
  left_inv := G.inverse_involutive
  right_inv := G.inverse_involutive
  contMDiff_toFun := hi
  contMDiff_invFun := hi

omit [IsManifold (modelWithCorners n) ∞ O] [IsManifold (modelWithCorners n) ∞ A] in
/-- Source étaleness is derived from target étaleness and smooth inversion. -/
theorem sourceEtaleOfTarget
    (ht : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ G.target)
    (hi : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ G.inverse) :
    IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ G.source := by
  have he : G.target ∘ G.inverse = G.source := funext (Laws.inverse_target (G := G))
  rw [← he]
  intro a
  exact ((G.inverseDiffeomorph hi).isLocalDiffeomorph a).comp (modelWithCorners n) O (ht (G.inverse a))

/-- Smooth primitive operations; source étaleness is not an additional input. -/
structure Geometry where
  target_etale : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ G.target
  unit_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ G.unit
  inverse_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ G.inverse
  composition_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞
    (fun q : Model target_etale.contMDiff (G.sourceEtaleOfTarget target_etale inverse_smooth) => G.composition q)

namespace Geometry
variable {G} (S : G.Geometry (n := n))
abbrev source_etale := G.sourceEtaleOfTarget S.target_etale S.inverse_smooth
abbrev Composable := Model S.target_etale.contMDiff S.source_etale
end Geometry
end Geometry

end Operations
namespace Unit
open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff

def operations (M : Type) : Operations M M where
  source := id
  target := id
  unit := id
  inverse := id
  composition q := q.val.1

instance (M : Type) : (operations M).Laws where
  unit_source _ := rfl
  unit_target _ := rfl
  inverse_source _ := rfl
  inverse_target _ := rfl
  comp_source _ _ _ := rfl
  comp_target _ _ h := h
  id_comp _ := rfl
  comp_id _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl
  assoc _ _ _ _ _ := rfl

variable {n : ℕ} (M : Type) [TopologicalSpace M] [ChartedSpace (Space n) M]
  [IsManifold (modelWithCorners n) ∞ M]
theorem geometry : (operations M).Geometry (n := n) where
  target_etale := (Diffeomorph.refl (modelWithCorners n) M ∞).isLocalDiffeomorph
  unit_smooth := contMDiff_id
  inverse_smooth := contMDiff_id
  composition_smooth := (sheets _ _).smooth_proj
end Unit

namespace Action
open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {n : ℕ} {G M : Type} [Group G] [MulAction G M]
  [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (modelWithCorners n) ∞ M]

def operations : Operations M (SmoothActionGroupoid.ArrowModel (d := n) (G := G) (M := M)) where
  source := SmoothActionGroupoid.source
  target := SmoothActionGroupoid.target
  unit := SmoothActionGroupoid.unit
  inverse := SmoothActionGroupoid.inverse
  composition := SmoothActionGroupoid.composition

instance : (operations (n := n) (G := G) (M := M)).Laws where
  unit_source _ := rfl
  unit_target x := one_smul G x
  inverse_source _ := rfl
  inverse_target a := inv_smul_smul a.1 a.2
  comp_source _ _ _ := rfl
  comp_target a b h := by
    change (b.1 * a.1) • a.2 = b.1 • b.2
    rw [mul_smul]
    exact congrArg (fun x => b.1 • x) h
  id_comp a := by
    apply Prod.ext
    · exact mul_one a.1
    · rfl
  comp_id a := by
    apply Prod.ext
    · exact one_mul a.1
    · rfl
  inv_comp a := by
    apply Prod.ext
    · exact mul_inv_cancel a.1
    · rfl
  comp_inv a := by
    apply Prod.ext
    · exact inv_mul_cancel a.1
    · rfl
  assoc a b c _ _ := by
    apply Prod.ext
    · exact (mul_assoc c.1 b.1 a.1).symm
    · rfl

variable (smoothAction : ∀ g : G, ContMDiff (modelWithCorners n) (modelWithCorners n) ∞
  (fun x : M => g • x))
include smoothAction in
theorem geometry : (operations (n := n) (G := G) (M := M)).Geometry (n := n) where
  target_etale := SmoothActionGroupoid.target_etale' smoothAction
  unit_smooth := SmoothActionGroupoid.unit_smooth
  inverse_smooth := SmoothActionGroupoid.inverse_smooth smoothAction
  composition_smooth := by
    let := SmoothActionGroupoid.composableCharts smoothAction
    exact (SmoothActionGroupoid.composition_smooth smoothAction).comp (fromModel_smooth _ _)
end Action

end SquareKit.SmoothNativeGroupoid
