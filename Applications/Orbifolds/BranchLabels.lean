import Applications.Orbifolds.ProperLocalBranches
import Applications.Orbifolds.LocalBranchRestriction
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! Finite label predicates for ordinary endpoint fibers of proper étale anchors. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace Topology
open scoped Manifold ContDiff
namespace Orbifolds.LocalBranches

variable {EA EX EY HA HX HY A X Y : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  [TopologicalSpace HA] [TopologicalSpace HX] [TopologicalSpace HY]
  [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
  [ChartedSpace HA A] [ChartedSpace HX X] [ChartedSpace HY Y]
  {IA : ModelWithCorners ℝ EA HA} {IX : ModelWithCorners ℝ EX HX}
  {IY : ModelWithCorners ℝ EY HY}
  {s : A → X} {t : A → Y}

namespace Diagram
variable {J : Type*} {U : Opens X} {V : Opens Y} (D : Diagram IA IX s t U V J)

/-- For a fixed branch the source fixes the only possible argument. -/
def reaches (x : U) (y : V) (i : J) : Prop :=
  ∃ h : x.val ∈ D.domain i, D.branch i ⟨x.val, h⟩ = y

def labels (x : U) (y : V) :
    {a : A // s a = x.val ∧ t a = y.val} ≃ {i : J // D.reaches x y i} :=
  (D.fiberEquiv x y).trans {
    toFun := fun z => ⟨z.1, by
      obtain ⟨i,u,rfl,rfl⟩ := z
      exact ⟨u.property, rfl⟩⟩
    invFun := fun i => ⟨i.val, ⟨x.val, i.property.choose⟩, rfl, i.property.choose_spec⟩
    left_inv := by rintro ⟨i,u,rfl,rfl⟩; rfl
    right_inv := by intro i; rfl }

theorem label_mem (x : U) (y : V) (a : {a : A // s a = x.val ∧ t a = y.val}) :
    a.val ∈ D.piece (D.labels x y a).val :=
  D.mem_index ⟨a.val, by simpa only [a.property.1] using x.property,
    by simpa only [a.property.2] using y.property⟩

theorem labels_restrict (hs : ContMDiff IA IX ∞ s) (ht : ContMDiff IA IY ∞ t)
    {U' : Opens X} {V' : Opens Y} (hU : U' ≤ U) (hV : V' ≤ V) (x : U') (y : V')
    (a : {a : A // s a = x.val ∧ t a = y.val}) :
    ((D.restrict hs ht U' V' hU hV).labels x y a).val =
      (D.labels (Opens.inclusion hU x) (Opens.inclusion hV y) a).val :=
  D.unique_piece ((D.restrict hs ht U' V' hU hV).label_mem x y a).1
    (D.label_mem (Opens.inclusion hU x) (Opens.inclusion hV y) a)

end Diagram

theorem compact_bisections [T2Space A] [T2Space (X × Y)] [CompactlyCoherentSpace (X × Y)]
    (hs : IsLocalDiffeomorph IA IX ∞ s) (ht : IsLocalDiffeomorph IA IY ∞ t)
    (hp : ∀ ⦃K : Set (X × Y)⦄, IsCompact K → IsCompact ((fun a => (s a,t a)) ⁻¹' K))
    (x : X) (y : Y) :
    Finite {a : A // s a = x ∧ t a = y} ∧
      ∃ U : Opens X, ∃ V : Opens Y, x ∈ U ∧ y ∈ V ∧
        ∃ D : Diagram IA IX s t U V {a // s a = x ∧ t a = y}, Nonempty (Bisections D IY) := by
  have proper := isProperMap_iff_isCompact_preimage.mpr
    ⟨hs.contMDiff.continuous.prodMk ht.contMDiff.continuous, hp⟩
  exact ⟨(anchorFiber_finite hs proper x y).to_subtype, exists_bisection_diagram hs ht proper x y⟩

end Orbifolds.LocalBranches
