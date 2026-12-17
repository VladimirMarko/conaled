import Applications.Matroid.PluckerBandQuadric

/-! # Degenerate points of the homogeneous Plücker cone -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidPluckerBand
open Applications.Matroid Coefficients PluckerCharts PluckerBand

variable {B : Type*} [CommMonoidWithZero B] [NullRelation B] [Band B]

def six : Hom (PluckerBand.Algebra (Fin 4) 2) B ≃ PluckerHomogeneous.Point B :=
  (PluckerBand.homEquiv (Fin 4) 2).trans quadricEquiv

theorem diagonal (q : Point B (Fin 4) 2) : q.val ![0,0] = 0 :=
  q.repeated _ 0 1 (by decide) rfl

/-- Only the first increasing minor can be nonzero. -/
def axis (b : B) : PluckerHomogeneous.Point B :=
  ⟨fun i => if i = .p12 then b else 0, by simp [quadric, -Multiset.cons_zero]⟩

theorem axis_minor (b : B) :
    (extend (axis b)).val ![0,1] = b ∧ (extend (axis b)).val ![2,3] = 0 := by
  exact ⟨extend_pair (axis b) .p12, extend_pair (axis b) .p34⟩

/-- A nonzero minor killed by reduction modulo two collapses the entire point. -/
theorem collapse :
    let p := extend (axis (2 : ZMod 4))
    let f := Hom.ofRingHom (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
    p.Nonzero ∧ p.map f = vertex (ZMod 2) (Fin 4) 2 := by
  intro p f
  refine ⟨⟨![0,1], by rw [show p.val ![0,1] = 2 from (axis_minor _).1]; decide⟩, ?_⟩
  apply quadricEquiv.injective
  apply Subtype.ext
  funext i
  change f ((extend _).val (FieldChart.pair i)) = 0
  rw [extend_pair]
  change f (if i = .p12 then 2 else 0) = 0
  split
  · change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0
    rw [map_ofNat]
    decide
  · exact f.map_zero

theorem empty_ground {n : ℕ} (p : Point B Empty (n+1)) : p = vertex B Empty (n+1) :=
  p.eq_vertex_of_overrank (by simp)

end Examples.MatroidPluckerBand
