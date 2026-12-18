import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! A homogeneous ideal lets the component projections descend to the quotient. -/
set_option autoImplicit false
noncomputable section
open DirectSum
namespace SquareKit.GradedQuotient
variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
  (G : ℕ → Submodule R A) [GradedRing G] (I : Ideal A)

def piece (n : ℕ) : Submodule R (A ⧸ I) :=
  (G n).map (Ideal.Quotient.mkₐ R I).toLinearMap

omit [GradedRing G] in
lemma mem {n : ℕ} {x : A ⧸ I} :
    x ∈ piece G I n ↔ ∃ a ∈ G n, Ideal.Quotient.mk I a = x :=
  Submodule.mem_map

instance : SetLike.GradedMonoid (piece G I) where
  one_mem := (mem G I).mpr ⟨1, SetLike.one_mem_graded G, map_one _⟩
  mul_mem := by
    intro i j a b ha hb
    obtain ⟨x, hx, rfl⟩ := (mem G I).mp ha
    obtain ⟨y, hy, rfl⟩ := (mem G I).mp hb
    exact (mem G I).mpr ⟨_, SetLike.mul_mem_graded hx hy, map_mul _ x y⟩

private def component (i : ℕ) : G i →+ piece G I i where
  toFun x := ⟨Ideal.Quotient.mk I x, (mem G I).mpr ⟨_, x.property, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)


private def split (h : I.IsHomogeneous G) : (A ⧸ I) →+ ⨁ n, piece G I n :=
  QuotientAddGroup.lift I.toAddSubgroup
    ((DirectSum.map (component G I)).comp (decomposeAddEquiv G).toAddMonoidHom) (by
      intro x hx
      apply AddMonoidHom.mem_ker.mpr
      apply DirectSum.ext
      intro i
      rw [AddMonoidHom.comp_apply, DirectSum.map_apply]
      exact Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (h i hx)))

abbrev grading (h : I.IsHomogeneous G) : GradedRing (piece G I) where
  toDecomposition := Decomposition.ofAddHom _ (split G I h) (by
    have eq : (DirectSum.coeAddMonoidHom (piece G I)).comp (DirectSum.map (component G I)) =
        (Ideal.Quotient.mk I).toAddMonoidHom.comp (DirectSum.coeAddMonoidHom G) := by
      apply DirectSum.addHom_ext
      intro i y
      simp only [AddMonoidHom.comp_apply, DirectSum.map_of, DirectSum.coeAddMonoidHom_of]
      rfl
    apply AddMonoidHom.ext
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (DirectSum.coeAddMonoidHom _).comp (DirectSum.map (component G I))
      (decompose G a) = Ideal.Quotient.mk I a
    rw [eq, AddMonoidHom.comp_apply]
    exact congrArg (Ideal.Quotient.mk I) ((decomposeAddEquiv G).symm_apply_apply a)) (by
    apply DirectSum.addHom_ext
    intro i x
    obtain ⟨a, ha, he⟩ := (mem G I).mp x.property
    have hx : x = component G I i ⟨a, ha⟩ := Subtype.ext he.symm
    rw [hx, AddMonoidHom.comp_apply, DirectSum.coeAddMonoidHom_of]
    change DirectSum.map (component G I) (decompose G a) = _
    rw [decompose_of_mem G ha, DirectSum.map_of]
    rfl)

end SquareKit.GradedQuotient
