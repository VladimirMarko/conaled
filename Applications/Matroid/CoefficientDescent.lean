import Applications.Matroid.Coefficients

/-! # Factoring coefficient maps through embeddings reflecting null sums -/
set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.Coefficients.Hom
variable {A F G : Type*} [MulZeroOneClass A] [MulZeroOneClass F] [MulZeroOneClass G]
  [NullRelation A] [NullRelation F] [NullRelation G]

/-- Landing in the image suffices when null relations on the smaller
coefficient object are induced from the larger one. -/
theorem factor_of_reflects (i : Hom F G) (hi : Function.Injective i)
    (hr : ∀ s : Multiset F, IsNull (s.map i) → IsNull s)
    (f : Hom A G) (h : ∀ x, f x ∈ Set.range i) :
    ∃! g : Hom A F, i.comp g = f := by
  choose g hg using h
  let k : Hom A F :=
    { toFun := g
      map_zero' := hi (by rw [hg,map_zero,map_zero])
      map_one' := hi (by rw [hg,map_one,map_one])
      map_mul' := fun a b ↦ hi (by rw [hg,map_mul,map_mul,hg,hg])
      map_null := by
        intro s hs
        apply hr
        rw [Multiset.map_map,show i ∘ g = ⇑f from funext hg]
        exact f.map_null hs }
  refine ⟨k,ext hg,?_⟩
  intro j hj
  apply ext
  intro x
  exact hi ((congrArg (fun p : Hom A G ↦ p x) hj).trans (hg x).symm)

end Applications.Matroid.Coefficients.Hom
