import Applications.Matroid.ExchangeNormalization

/-! # Strong representations of fixed support modulo label rescaling -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients ExchangeNormalization

/-- Restrict the ambient orbit relation to one native matroid. -/
abbrev RescalingClasses {E : Type*} [Finite E] (M : _root_.Matroid E) (r : ℕ)
    (F : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F] :=
  Quotient (Setoid.comap (Subtype.val :
    {P : StrongCoefficientMatroid F E r // P.native = M} → StrongCoefficientMatroid F E r)
    (MulAction.orbitRel (E → Fˣ) _))

namespace RescalingClasses
variable {E F G H : Type*} [Finite E] {M : _root_.Matroid E} {r : ℕ}
  [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]
  [CommGroupWithZero H] [NullRelation H] [Tract H]

def ofRep (P : StrongCoefficientMatroid F E r) (hP : P.native = M) :
    RescalingClasses M r F := Quotient.mk _ ⟨P,hP⟩

variable {P Q : StrongCoefficientMatroid F E r} {hP : P.native = M} {hQ : Q.native = M}

theorem eq_iff : ofRep P hP = ofRep Q hQ ↔ ∃ t : E → Fˣ, t • Q = P := by
  rw [ofRep,ofRep,Quotient.eq]
  change MulAction.orbitRel (E → Fˣ) _ P Q ↔ _
  rw [MulAction.orbitRel_apply,MulAction.mem_orbit_iff]

def map (f : Hom F G) : RescalingClasses M r F → RescalingClasses M r G :=
  Quotient.lift (fun p ↦ ofRep (StrongCoefficientMatroid.map f p.val)
    ((StrongCoefficientMatroid.native_map f p.val).trans p.property)) (by
      intro p q h
      change MulAction.orbitRel (E → Fˣ) _ p.val q.val at h
      obtain ⟨t,ht⟩ := MulAction.mem_orbit_iff.mp h
      exact eq_iff.mpr ⟨_,(StrongCoefficientMatroid.map_smul t q.val f).symm.trans
        (congrArg (StrongCoefficientMatroid.map f) ht)⟩)

theorem map_ofRep (f : Hom F G) :
    map f (ofRep P hP) =
      ofRep (StrongCoefficientMatroid.map f P) ((StrongCoefficientMatroid.native_map f P).trans hP) :=
  rfl

@[simp] theorem map_id (a : RescalingClasses M r F) : map (Hom.id F) a = a := by
  induction a using Quotient.inductionOn with
  | _ p =>
    change map _ (ofRep p.val p.property) = ofRep p.val p.property
    rw [map_ofRep,eq_iff]
    exact ⟨1,by simp⟩

theorem map_comp (f : Hom F G) (g : Hom G H) (a : RescalingClasses M r F) :
    map (g.comp f) a = map g (map f a) := by
  induction a using Quotient.inductionOn with
  | _ p =>
    change map _ (ofRep p.val p.property) = map _ (map _ (ofRep p.val p.property))
    rw [map_ofRep,map_ofRep,map_ofRep,eq_iff]
    exact ⟨1,by simp [StrongCoefficientMatroid.map_comp]⟩

variable (c : Choice M r)

/-- The chosen normalized representative is independent of the input
representative, even when the exchange graph is disconnected. -/
def repr : RescalingClasses M r F → {P : StrongCoefficientMatroid F E r // P.native = M} :=
  Quotient.lift (fun p ↦ ⟨normalize p.val c p.property,normalize_native p.val c p.property⟩) (by
    rintro ⟨P,hP⟩ ⟨Q,hQ⟩ h
    change MulAction.orbitRel (E → Fˣ) _ P Q at h
    obtain ⟨t,rfl⟩ := MulAction.mem_orbit_iff.mp h
    exact Subtype.ext (normalize_smul Q c hQ t))

theorem repr_ofRep : (repr c (ofRep P hP)).val = normalize P c hP := rfl

@[simp] theorem ofRep_repr (a : RescalingClasses M r F) :
    ofRep (repr c a).val (repr c a).property = a := by
  induction a using Quotient.inductionOn with
  | _ p =>
    change _ = ofRep p.val p.property
    exact eq_iff.mpr ⟨weights p.val c p.property,rfl⟩

theorem repr_map (f : Hom F G) (a : RescalingClasses M r F) :
    (repr c (map f a)).val = StrongCoefficientMatroid.map f (repr c a).val := by
  induction a using Quotient.inductionOn with
  | _ p => exact normalize_map p.val c p.property f

theorem normalize_eq_iff :
    normalize P c hP = normalize Q c hQ ↔ ∃ t : E → Fˣ, t • Q = P := by
  rw [← repr_ofRep,← repr_ofRep,← eq_iff (hP := hP) (hQ := hQ)]
  refine ⟨fun h ↦ ?_,fun h ↦ congrArg (fun a ↦ (repr c a).val) h⟩
  have he := congrArg (fun p ↦ ofRep p.val p.property) (Subtype.ext h)
  simpa using he

end RescalingClasses
end Applications.Matroid
