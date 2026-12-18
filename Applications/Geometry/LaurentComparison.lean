import Applications.Geometry.WeakLaurent

/-! # Extension of a base map with the variables held fixed -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Coefficients.LaurentBand.Presentation
universe u v
variable {A B X Y : BandCat.{u}} {I : Type v}
  (p : Presentation A I X) (q : Presentation B I Y) (b : Hom A B)

def extend : Hom X Y := (p.split Y).symm (q.base.comp b,q.unit)

theorem extend_base : (p.extend q b).comp p.base = q.base.comp b :=
  congrArg Prod.fst ((p.split Y).apply_symm_apply (q.base.comp b,q.unit))

theorem extend_unit (i : I) : (p.extend q b).onUnits (p.unit i) = q.unit i :=
  congrFun (congrArg Prod.snd ((p.split Y).apply_symm_apply (q.base.comp b,q.unit))) i

theorem extend_unique (f : Hom X Y) (hb : f.comp p.base = q.base.comp b)
    (hu : ∀ i, f.onUnits (p.unit i) = q.unit i) : f = p.extend q b :=
  p.hom_ext (hb.trans (p.extend_base q b).symm)
    (fun i ↦ (hu i).trans (p.extend_unit q b i).symm)

theorem extend_inverse (a : Hom B A) (h : a.comp b = Hom.id A) :
    (q.extend p a).comp (p.extend q b) = Hom.id X := by
  apply p.hom_ext
  · rw [Hom.comp_assoc,extend_base,← Hom.comp_assoc,extend_base,Hom.comp_assoc,h,
      Hom.comp_id,Hom.id_comp]
  intro i
  change (q.extend p a).onUnits ((p.extend q b).onUnits (p.unit i)) = _
  rw [extend_unit,extend_unit]
  rfl

/-- An inverse on the extensions descends by evaluating variables at one. -/
theorem inverse_iff :
    (∃ g : Hom Y X, g.comp (p.extend q b) = Hom.id X ∧
      (p.extend q b).comp g = Hom.id Y) ↔
    ∃ a : Hom B A, a.comp b = Hom.id A ∧ b.comp a = Hom.id B := by
  constructor
  · rintro ⟨g,hg,hf⟩
    let r := (p.split A).symm (Hom.id A,fun _ ↦ 1)
    let s := (q.split B).symm (Hom.id B,fun _ ↦ 1)
    have hr : r.comp p.base = Hom.id A :=
      congrArg Prod.fst ((p.split A).apply_symm_apply (Hom.id A,fun _ ↦ 1))
    have hs : s.comp q.base = Hom.id B :=
      congrArg Prod.fst ((q.split B).apply_symm_apply (Hom.id B,fun _ ↦ 1))
    have he : b.comp r = s.comp (p.extend q b) := by
      apply p.hom_ext
      · rw [Hom.comp_assoc,hr,Hom.comp_id,Hom.comp_assoc,extend_base,← Hom.comp_assoc,
          hs,Hom.id_comp]
      intro i
      change b.onUnits (r.onUnits (p.unit i)) = s.onUnits ((p.extend q b).onUnits (p.unit i))
      have hu : r.onUnits (p.unit i) = 1 :=
        congrFun (congrArg Prod.snd ((p.split A).apply_symm_apply (Hom.id A,fun _ ↦ 1))) i
      rw [hu,map_one,extend_unit]
      exact (congrFun (congrArg Prod.snd
        ((q.split B).apply_symm_apply (Hom.id B,fun _ ↦ 1))) i).symm
    refine ⟨r.comp (g.comp q.base),?_,?_⟩
    · rw [Hom.comp_assoc,Hom.comp_assoc,← extend_base p q b,← Hom.comp_assoc g,hg,
        Hom.id_comp,hr]
    rw [← Hom.comp_assoc,he,Hom.comp_assoc,← Hom.comp_assoc (p.extend q b),hf,
      Hom.id_comp,hs]
  rintro ⟨a,h,k⟩
  exact ⟨q.extend p a,p.extend_inverse q b a h,q.extend_inverse p a b k⟩

end Applications.Matroid.Coefficients.LaurentBand.Presentation

namespace Applications.Matroid.WeakFoundation
open Coefficients ExchangeNormalization PluckerBand.Realization PluckerBand.WeakRealization
universe u
variable {E : Type u} [Finite E] {M : _root_.Matroid E}
  {i : Fin M.eRank.toNat → E} (hE : M.E = Set.univ) (hi : i ∈ bases M)
  (c : Choice M M.eRank.toNat)

local notation "P" => presentation hE hi c
local notation "Q" => StrongFoundation.presentation hE hi c
local notation "b" => comparisonBase hE hi c

theorem comparison_eq :
    comparison hE hi = (P).extend Q b :=
  (P).extend_unique Q b _ (comparison_base hE hi c) (comparison_unit hE hi c)

theorem invertible_iff :
    PluckerBand.WeakRealization.Invertible hE hi ↔ ∃ a : Hom (StrongFoundation.Carrier hE hi c) (Carrier hE hi c),
      a.comp b = Hom.id _ ∧ (b).comp a = Hom.id _ := by
  unfold PluckerBand.WeakRealization.Invertible
  rw [comparison_eq hE hi c]
  exact (P).inverse_iff Q b

variable {n : ℕ} (e : Fin n ≃ c.Nonroot)
local notation "W" => LaurentBand.presentation (foundationBand hE hi c) e
local notation "S" => LaurentBand.presentation (StrongFoundation.foundationBand hE hi c) e

/-- In ordered Laurent coordinates the comparison acts only on coefficients. -/
theorem comparison_laurent :
    (comparison hE hi).comp ((W).compare P) = ((S).compare Q).comp ((W).extend S b) := by
  apply (W).hom_ext (Y := StrongFoundation.realizationBand hE hi)
  · rw [Hom.comp_assoc,LaurentBand.Presentation.compare_base,Hom.comp_assoc,
      LaurentBand.Presentation.extend_base,← Hom.comp_assoc,LaurentBand.Presentation.compare_base]
    exact comparison_base hE hi c
  intro x
  change (comparison hE hi).onUnits (((W).compare P).onUnits ((W).unit x)) =
    ((S).compare Q).onUnits (((W).extend S b).onUnits ((W).unit x))
  rw [LaurentBand.Presentation.compare_unit,LaurentBand.Presentation.extend_unit,
    LaurentBand.Presentation.compare_unit]
  exact comparison_unit hE hi c x

end Applications.Matroid.WeakFoundation
