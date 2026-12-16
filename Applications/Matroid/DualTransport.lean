import Applications.Matroid.FieldTransport

/-! # Field duality under changes of presentation and coefficients -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Coefficients
variable {E D : Type*} [Fintype E] [Fintype D]
section
variable {k : Type*} [CommSemiring k]

/-- A pair of maps preserving the dot product transports annihilators
when the map on the second argument is surjective. -/
theorem orthogonal_map_of_dot (W : Submodule k (E → k))
    (L N : (E → k) →ₗ[k] (D → k)) (hn : Function.Surjective N)
    (h : ∀ x y, dotProduct (L x) (N y) = dotProduct x y) :
    (W.map L).orthogonalBilin (dotProductBilin k k) =
      (W.orthogonalBilin (dotProductBilin k k)).map N := by
  ext z
  constructor
  · intro hz
    obtain ⟨y,rfl⟩ := hn z
    refine ⟨y,fun x hx ↦ ?_,rfl⟩
    change dotProduct x y = 0
    rw [← h]
    exact hz _ ⟨x,hx,rfl⟩
  rintro ⟨y,hy,rfl⟩ _ ⟨x,hx,rfl⟩
  change dotProduct (L x) (N y) = 0
  rw [h]
  exact hy x hx

end
variable {k K : Type*} [Field k] [Field K] {r : ℕ}

theorem dual_smul (t : E → kˣ) (P : StrongCoefficientMatroid k E r) :
    dual (t • P) = t⁻¹ • dual P := by
  apply (subspaceEquiv (k := k) (E := E) (r := Fintype.card E - r)).injective
  apply Subtype.ext
  change (toSubspace _).val = (toSubspace _).val
  rw [toSubspace_dual,toSubspace_smul_val,toSubspace_dual]
  unfold RankSubspace.dual
  simp only [toSubspace_smul_val]
  apply orthogonal_map_of_dot _ _ _ (labelScale t⁻¹).surjective
  intro x y
  apply Finset.sum_congr rfl
  intro i _
  change ((t i : k) * x i) * (↑(t i)⁻¹ * y i) = x i * y i
  rw [mul_mul_mul_comm,Units.mul_inv,one_mul]

theorem dual_relabel (e : E ≃ D) (P : StrongCoefficientMatroid k E r) :
    StrongCoefficientMatroid.castRank (congrArg (· - r) (Fintype.card_congr e).symm)
      (dual (P.relabel e)) = (dual P).relabel e := by
  apply (subspaceEquiv (k := k) (E := D) (r := Fintype.card E - r)).injective
  apply Subtype.ext
  change (toSubspace _).val = (toSubspace _).val
  rw [toSubspace_castRank_val,toSubspace_dual,toSubspace_relabel_val,toSubspace_dual]
  unfold RankSubspace.dual
  simp only [toSubspace_relabel_val]
  apply orthogonal_map_of_dot _ _ _ (LinearEquiv.funCongrLeft k k e.symm).surjective
  intro x y
  exact e.symm.sum_comp (fun i ↦ x i * y i)

/-- Scalar extension preserves the annihilator in complementary rank.
The target space is spanned by the images of all source vectors. -/
theorem dual_scalarExtend (f : k →+* K) (W : RankSubspace k E r) :
    (scalarExtend f W).dual = scalarExtend f W.dual := by
  apply Subtype.ext
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · change scalarSpan f W.dual.val ≤ (scalarSpan f W.val).orthogonalBilin (dotProductBilin K K)
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    have hs : scalarSpan f W.val ≤
        ((dotProductBilin K K).flip (fun i ↦ f (y.val i))).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x,rfl⟩
      change dotProduct (fun i ↦ f (x.val i)) (fun i ↦ f (y.val i)) = 0
      have ho : dotProduct x.val y.val = 0 := y.property x.val x.property
      simpa [dotProduct] using congrArg f ho
    exact fun _ hx ↦ hs hx
  rw [(scalarExtend f W).dual.property,(scalarExtend f W.dual).property]

theorem dual_map_hom (f : Hom k K) (P : StrongCoefficientMatroid k E r) :
    dual (P.map f) = (dual P).map f := by
  apply (subspaceEquiv (k := K) (E := E) (r := Fintype.card E - r)).injective
  change toSubspace (dual (P.map f)) = toSubspace ((dual P).map f)
  rw [toSubspace_dual,toSubspace_map_hom,toSubspace_map_hom,toSubspace_dual,dual_scalarExtend]

theorem dual_map (f : k →+* K) (P : StrongCoefficientMatroid k E r) :
    dual (P.map (Hom.ofRingHom f)) = (dual P).map (Hom.ofRingHom f) :=
  dual_map_hom _ _

end Applications.Matroid.FieldPlucker
