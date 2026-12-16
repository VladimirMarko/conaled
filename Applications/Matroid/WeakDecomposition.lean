import Applications.Matroid.WeakComponents

/-! # Three-term tract coordinates as separated sets of weak systems -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r : ℕ} {p : PluckerCoordinates F E r} {B D : Set E}

/-- The actual restrictions, with one member per basis component. -/
def componentSet (p : PluckerCoordinates F E r) : Set (PluckerCoordinates F E r) :=
  {q | ∃ B, ∃ hb : p.IsBase B, component hb = q}

theorem component_eq_of_path (hb : p.IsBase B) (hd : p.IsBase D)
    (path : BasisPath p.IsBase B D) : component hb = component hd := by
  apply PluckerCoordinates.ext
  intro x
  have he : BasisPath p.IsBase B (range x) ↔ BasisPath p.IsBase D (range x) :=
    ⟨path.symm.trans,path.trans⟩
  by_cases h : BasisPath p.IsBase B (range x)
  · exact (component_eq hb h).trans (component_eq hd (he.mp h)).symm
  simp [component,h,mt he.mpr h]

section Family
variable {ι : Type*} [Nonempty ι] {q : ι → PluckerCoordinates F E r}

/-- Every path stays in its starting member. Exchange inside that member
gives paths to all its bases. -/
theorem Separated.basisPath_glue_iff (h : Separated q) {i : ι}
    (hi : _root_.Matroid.ExchangeProperty (q i).IsBase)
    (hb : (q i).IsBase B) (D : Set E) :
    BasisPath h.glue.IsBase B D ↔ (q i).IsBase D := by
  constructor
  · intro path
    induction path with
    | refl => exact hb
    | @step C _ x y _ _ hn ih =>
      obtain ⟨j,hj⟩ := (h.glue_isBase_iff _).mp hn
      have hs : C \ insert y (C \ {x}) ⊆ {x} := by
        intro z hz
        by_contra hne
        exact hz.2 (Or.inr ⟨hz.1,hne⟩)
      have he := h ih hj ((ncard_le_ncard hs).trans (by simp))
      exact he.symm ▸ hj
  · intro hd
    exact (BasisPath.of_exchange hi hb hd hb.finite).mono
      fun _ ha ↦ (h.glue_isBase_iff _).mpr ⟨i,ha⟩

theorem Separated.component_glue (h : Separated q) {i : ι}
    (hi : _root_.Matroid.ExchangeProperty (q i).IsBase)
    (hb : (q i).IsBase B) : component ((h.glue_isBase_iff B).mpr ⟨i,hb⟩) = q i := by
  apply PluckerCoordinates.ext
  intro x
  by_cases hx : q i x = 0
  · simp [component,h.basisPath_glue_iff hi hb,isBase_range,hx]
  have path := (h.basisPath_glue_iff hi hb _).mpr (((q i).isBase_range x).mpr hx)
  exact (component_eq _ path).trans (h.glue_eq hx)

theorem Separated.componentSet_glue (h : Separated q)
    (hs : ∀ i, _root_.Matroid.ExchangeProperty (q i).IsBase) :
    h.glue.componentSet = range q := by
  ext c
  constructor
  · rintro ⟨A,ha,rfl⟩
    obtain ⟨i,hi⟩ := (h.glue_isBase_iff _).mp ha
    exact ⟨i,(h.component_glue (hs i) hi).symm⟩
  · rintro ⟨i,rfl⟩
    obtain ⟨A,ha⟩ := (q i).exists_base
    exact ⟨A,_,h.component_glue (hs i) ha⟩

end Family

/-- A nonempty set of weak systems, separated by at least three replacements. -/
structure IsDecomposition (S : Set (PluckerCoordinates F E r)) : Prop where
  nonempty : Nonempty S
  separated : Separated (fun c : S ↦ c.val)
  weak : ∀ c : S, c.val.Weak

theorem ThreeTerm.isDecomposition (hp : p.ThreeTerm) : IsDecomposition p.componentSet where
  nonempty := by
    obtain ⟨A,ha⟩ := p.exists_base
    exact ⟨⟨_,A,ha,rfl⟩⟩
  separated := by
    rintro ⟨_,A,ha,rfl⟩ ⟨_,C,hc,rfl⟩ B D hb hd hle
    have hAB := (component_isBase_iff ha B).mp hb
    have hCD := (component_isBase_iff hc D).mp hd
    have hDB := hp.basisPath hCD.finish hAB.finish hle
    exact Subtype.ext (component_eq_of_path ha hc ((hAB.trans hDB.symm).trans hCD.symm))
  weak := by
    rintro ⟨_,A,ha,rfl⟩
    exact hp.component_weak ha

variable {S : Set (PluckerCoordinates F E r)}

def IsDecomposition.assemble (h : IsDecomposition S) : PluckerCoordinates F E r :=
  let := h.nonempty
  h.separated.glue

theorem IsDecomposition.threeTerm (h : IsDecomposition S) : h.assemble.ThreeTerm := by
  let := h.nonempty
  exact h.separated.threeTerm fun i ↦ (h.weak i).2

theorem IsDecomposition.componentSet_assemble (h : IsDecomposition S) :
    h.assemble.componentSet = S := by
  let := h.nonempty
  exact (h.separated.componentSet_glue fun c ↦ (h.weak c).1).trans Subtype.range_coe

theorem ThreeTerm.assemble_componentSet (hp : p.ThreeTerm) :
    hp.isDecomposition.assemble = p := by
  let := hp.isDecomposition.nonempty
  apply PluckerCoordinates.ext
  intro x
  change hp.isDecomposition.separated.glue x = p x
  by_cases hx : p x = 0
  · rw [hx,Separated.glue_eq_zero_iff]
    rintro ⟨_,A,ha,rfl⟩
    simp [component,hx]
  have hb := (p.isBase_range x).mpr hx
  let c : p.componentSet := ⟨component hb,_,hb,rfl⟩
  have he : c.val x = p x := component_eq hb (.refl hb)
  exact (hp.isDecomposition.separated.glue_eq (i := c) (x := x)
    (show c.val x ≠ 0 by rw [he]; exact hx)).trans he

/-- No scalar quotient is taken on either side. The inverse glues the
values of the members on their disjoint supports. -/
def decompositionEquiv (F E : Type*) [CommGroupWithZero F] [NullRelation F] [Tract F] (r : ℕ) :
    {p : PluckerCoordinates F E r // p.ThreeTerm} ≃
      {S : Set (PluckerCoordinates F E r) // IsDecomposition S} where
  toFun p := ⟨_,p.property.isDecomposition⟩
  invFun S := ⟨_,S.property.threeTerm⟩
  left_inv p := Subtype.ext p.property.assemble_componentSet
  right_inv S := Subtype.ext S.property.componentSet_assemble

theorem ThreeTerm.eq_of_componentSet_eq {q : PluckerCoordinates F E r}
    (hp : p.ThreeTerm) (hq : q.ThreeTerm) (he : p.componentSet = q.componentSet) : p = q := by
  have eq : (⟨p,hp⟩ : {t : PluckerCoordinates F E r // t.ThreeTerm}) = ⟨q,hq⟩ :=
    (decompositionEquiv F E r).injective (Subtype.ext he)
  exact congrArg Subtype.val eq

theorem componentSet_eq_singleton_of_exchange (hp : _root_.Matroid.ExchangeProperty p.IsBase) :
    p.componentSet = {p} := by
  have he (A : Set E) (ha : p.IsBase A) : component ha = p := by
    apply PluckerCoordinates.ext
    intro x
    by_cases hx : p x = 0
    · simp [component,hx]
    exact component_eq ha (BasisPath.of_exchange hp ha ((p.isBase_range x).mpr hx) ha.finite)
  ext q
  constructor
  · rintro ⟨A,ha,rfl⟩
    exact he A ha
  · rintro rfl
    obtain ⟨A,ha⟩ := q.exists_base
    exact ⟨A,ha,he A ha⟩

theorem Weak.componentSet_eq_singleton (hp : p.Weak) : p.componentSet = {p} :=
  componentSet_eq_singleton_of_exchange hp.1

end Applications.Matroid.PluckerCoordinates
