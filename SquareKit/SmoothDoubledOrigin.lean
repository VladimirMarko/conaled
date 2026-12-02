import SquareKit.SmoothEtaleGluing
import Mathlib.Topology.Instances.Real.Lemmas
/-! The doubled-origin line as an actual non-Hausdorff smooth manifold. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory TopologicalSpace Topology Set
namespace SquareKit.SmoothEtaleGluing.DoubledOrigin
open ManifoldRealization
open scoped Manifold ContDiff
abbrev Line := Space 1

def overlap (i j : Bool) : Opens Line :=
  if i = j then ⊤ else ⟨{0}ᶜ, isClosed_singleton.isOpen_compl⟩

abbrev core : TopCat.GlueData.MkCore where
  J := Bool
  U _ := TopCat.of Line
  V := overlap
  t i j := TopCat.ofHom ⟨fun x => ⟨x.val, by simpa only [overlap, eq_comm] using x.property⟩,
    by fun_prop⟩
  V_id i := by simp [overlap]
  t_id i := rfl
  t_inter := by
    intro i j k x hx
    by_cases h : j = k
    · simp [overlap,h]
    · change x.val ∈ overlap j k
      simp only [overlap, ite_eq_right h, Opens.mem_mk, mem_compl_iff, mem_singleton_iff]
      by_cases hi : i = j
      · subst j
        simpa only [overlap, ite_eq_right h, Opens.mem_mk, mem_compl_iff, mem_singleton_iff] using hx
      · simpa only [overlap, ite_eq_right hi, Opens.mem_mk, mem_compl_iff, mem_singleton_iff] using x.property
  cocycle _ _ _ _ _ := rfl

abbrev data : TopCat.GlueData := TopCat.GlueData.mk' core
abbrev Total := data.toGlueData.glued

def projection : Total ⟶ TopCat.of Line :=
  SmoothEtaleGluing.projection data (fun _ => 𝟙 (TopCat.of Line)) (by intro i j; ext x; rfl)

def sheets : SmoothLocalHomeomorph.ProjectionSheets projection :=
  projectionSheets data (fun _ => 𝟙 (TopCat.of Line)) (by intro i j; ext x; rfl)
    (fun _ => (Homeomorph.refl Line).isLocalHomeomorph)

instance : ChartedSpace (Space 1) Total := sheets.chartedSpace
instance : IsManifold (modelWithCorners 1) ∞ Total := sheets.isManifold

def origin (i : Bool) : Total := data.toGlueData.ι i (0 : Line)

theorem origins_ne : origin false ≠ origin true := by
  intro h
  obtain ⟨x,hx,_⟩ := (data.ι_eq_iff_rel false true (0 : Line) (0 : Line)).mp h
  have hz : x.val = 0 := hx
  have hn : x.val ≠ 0 := x.property
  exact hn hz

theorem inclusions_agree {x : Line} (hx : x ≠ 0) :
    data.toGlueData.ι false x = data.toGlueData.ι true x :=
  (data.ι_eq_iff_rel false true x x).mpr ⟨⟨x,hx⟩,rfl,rfl⟩

theorem not_t2Space : ¬ T2Space Total := by
  intro h
  let := h
  have he : (data.toGlueData.ι false : Line → Total) = data.toGlueData.ι true :=
    Continuous.ext_on (dense_compl_singleton (0 : Line))
      (data.toGlueData.ι false).hom.continuous (data.toGlueData.ι true).hom.continuous
      (fun x hx => inclusions_agree hx)
  exact origins_ne (congrFun he (0 : Line))
end SquareKit.SmoothEtaleGluing.DoubledOrigin
