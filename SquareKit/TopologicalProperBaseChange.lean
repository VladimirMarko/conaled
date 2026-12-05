import Mathlib.Topology.LocalAtTarget
import Mathlib.Topology.Maps.Proper.UniversallyClosed

/-! Bourbaki properness of actual topological pullbacks, without separation assumptions. -/
noncomputable section
set_option autoImplicit false
namespace SquareKit.TopologicalProperBaseChange
open Set Topology
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (f : X → Y) (g : Z → Y)

abbrev Pullback := {p : X × Z // f p.1 = g p.2}
def first (p : Pullback f g) : X := p.val.1
def second (p : Pullback f g) : Z := p.val.2

theorem first_continuous : Continuous (first f g) := continuous_fst.comp continuous_subtype_val
theorem second_continuous : Continuous (second f g) := continuous_snd.comp continuous_subtype_val

/-- Universal closedness gives closedness of the actual pullback projection. -/
theorem second_isClosedMap (hf : IsProperMap f) (hg : Continuous g) : IsClosedMap (second f g) := by
  intro s hs
  obtain ⟨t, ht, hts⟩ := isClosed_induced_iff.mp hs
  have he : second f g '' s = (fun z => (g z,z)) ⁻¹' (Prod.map f id '' t) := by
    rw [← hts]
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.val,hp,Prod.ext p.property rfl⟩
    · rintro ⟨⟨x,z'⟩, hx, h⟩
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      change z' = z at h₂
      subst z'
      exact ⟨⟨(x,z),h₁⟩,hx,rfl⟩
  rw [he]
  exact (hf.universally_closed Z t ht).preimage (hg.prodMk continuous_id)

/-- Base change preserves Bourbaki properness on the literal subtype pullback. -/
theorem second_isProperMap (hf : IsProperMap f) (hg : Continuous g) : IsProperMap (second f g) := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨second_continuous f g, second_isClosedMap f g hf hg, fun z => ?_⟩
  let A : Set X := f ⁻¹' {g z}
  have hA : IsCompact A := hf.isCompact_preimage isCompact_singleton
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let lift : A → Pullback f g := fun x => ⟨(x.val,z),x.property⟩
  have hl : Continuous lift := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have he : lift '' univ = second f g ⁻¹' {z} := by
    ext p
    constructor
    · rintro ⟨x,_,rfl⟩
      rfl
    · intro hp
      change p.val.2 = z at hp
      refine ⟨⟨p.val.1,?_⟩,mem_univ _,?_⟩
      · exact p.property.trans (congrArg g hp)
      · apply Subtype.ext
        exact Prod.ext rfl hp.symm
  rw [← he]
  exact isCompact_univ.image hl

/-- A quotient cover reflects properness of the actual pullback projection. -/
theorem isProperMap_of_second (hf : Continuous f) (hg : IsQuotientMap g)
    (hp : IsProperMap (second f g)) : IsProperMap f := by
  rw [isProperMap_iff_isClosedMap_and_compact_fibers]
  refine ⟨hf, ?_, fun y => ?_⟩
  · intro s hs
    apply hg.isCoinducing.isClosed_preimage.mp
    have he : g ⁻¹' (f '' s) = second f g '' (first f g ⁻¹' s) := by
      ext z
      constructor
      · rintro ⟨x,hx,hxz⟩
        exact ⟨⟨(x,z),hxz⟩,hx,rfl⟩
      · rintro ⟨p,hp,rfl⟩
        exact ⟨p.val.1,hp,p.property⟩
    rw [he]
    exact hp.isClosedMap _ (hs.preimage (first_continuous f g))
  · obtain ⟨z,hz⟩ := hg.surjective y
    have he : first f g '' (second f g ⁻¹' {z}) = f ⁻¹' {y} := by
      ext x
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact p.property.trans ((congrArg g hp).trans hz)
      · intro hx
        exact ⟨⟨(x,z),hx.trans hz.symm⟩,rfl,rfl⟩
    rw [← he]
    exact (hp.isCompact_preimage isCompact_singleton).image (first_continuous f g)

theorem isProperMap_iff_second (hf : Continuous f) (hg : IsQuotientMap g) :
    IsProperMap f ↔ IsProperMap (second f g) :=
  ⟨fun h => second_isProperMap f g h hg.continuous, isProperMap_of_second f g hf hg⟩

end SquareKit.TopologicalProperBaseChange
