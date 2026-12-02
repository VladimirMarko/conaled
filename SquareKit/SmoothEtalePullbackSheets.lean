import SquareKit.SmoothEtalePullback
import Mathlib.Topology.IsLocalHomeomorph
/-! Pullback stability of local homeomorphisms on the actual subtype topology. -/
noncomputable section
set_option autoImplicit false
open Set Topology
namespace SquareKit.SmoothEtalePullback
open SmoothTransversePullback
variable {M N B : Type} [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace B]
  {f : M → B} {g : N → B}

theorem first_isLocalHomeomorph (hf : Continuous f) (hg : IsLocalHomeomorph g) :
    IsLocalHomeomorph (fst : Pullback f g → M) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro q
  obtain ⟨e,hq,he⟩ := hg q.val.2
  let S : Set (Pullback f g) := {z | z.val.2 ∈ e.source}
  let T : Set M := f ⁻¹' e.target
  have hS : IsOpen S := e.open_source.preimage SmoothTransversePullback.continuous_snd
  have hT : IsOpen T := e.open_target.preimage hf
  let h : S ≃ₜ T := {
    toFun := fun z => ⟨z.val.val.1, by
      change f z.val.val.1 ∈ e.target
      rw [z.val.property, congrFun he z.val.val.2]
      exact e.map_source z.property⟩
    invFun := fun x => ⟨⟨(x.val,e.symm (f x.val)), by
      change f x.val = g (e.symm (f x.val))
      rw [congrFun he (e.symm (f x.val))]
      exact (e.right_inv x.property).symm⟩, e.map_target x.property⟩
    left_inv := by
      intro z
      apply Subtype.ext
      apply Subtype.ext
      change (z.val.val.1, e.symm (f z.val.val.1)) = z.val.val
      apply Prod.ext
      · rfl
      · change e.symm (f z.val.val.1) = z.val.val.2
        rw [z.val.property, congrFun he z.val.val.2]
        exact e.left_inv z.property
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by
      have hc : Continuous (fun x : T => e.symm (f x.val)) :=
        e.symm.continuousOn.comp_continuous (hf.comp continuous_subtype_val) (fun x => x.property)
      fun_prop }
  refine ⟨S,hS.mem_nhds hq,?_⟩
  exact hT.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
end SquareKit.SmoothEtalePullback
