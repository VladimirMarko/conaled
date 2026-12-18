import Applications.Geometry.Nisnevich.Restriction

/-! Point lifting for covering sieves, including detection of the empty cover. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
universe u
variable {S : Scheme.{u}} {X : SmoothSite S}

lemma point_lift {R : Sieve X} (h : R ∈ topology S X) (x : X.left) :
    ∃ (U : SmoothSite S) (f : U ⟶ X), R f ∧ ∃ y, f.left y = x := by
  have hh := ((coverage S).saturate_iff_saturate_toPrecoverage).mpr h
  clear h
  induction hh with
  | of X R hR =>
    obtain ⟨ι, U, f, rfl⟩ := R.exists_eq_ofArrows
    obtain ⟨i, y, e, _⟩ := ((family_iff U f).mp hR).1 x
    exact ⟨_, f i, Sieve.ofArrows_mk U f i, y, e⟩
  | top X => exact ⟨X, 𝟙 X, trivial, x, rfl⟩
  | transitive X R Q h h' ih ih' =>
    obtain ⟨U, f, hf, y, rfl⟩ := ih x
    obtain ⟨V, g, hg, z, rfl⟩ := ih' hf y
    exact ⟨V, g ≫ f, hg, z, rfl⟩

lemma bot_cover_iff : (⊥ : Sieve X) ∈ topology S X ↔ IsEmpty X.left := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨_, _, hf, _⟩ := point_lift h x
    exact hf
  · intro h
    exact squareTopology_le _ (empty_mem_squareTopology X)

end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
