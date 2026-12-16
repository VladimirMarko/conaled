import Applications.Matroid.WeakDecomposition
import Applications.Matroid.ThreeTermComponents

/-! # Decomposition of three-term field coordinates into strong systems -/

set_option autoImplicit false
set_option warningAsError true
namespace Applications.Matroid.FieldPlucker
open Set PluckerCoordinates
universe u v
variable {k : Type u} {E : Type v} [Field k] {r : ℕ}
  {ι : Type*} [Nonempty ι] {q : ι → PluckerCoordinates k E r}

/-- A single member's replacements, including the zero ones, survive gluing. -/
theorem replacementMinors_glue (h : Separated q) {i : ι} (hi : (q i).Strong)
    {b : Fin r → E} (hb : q i b ≠ 0) :
    replacementMinors h.glue (show h.glue b ≠ 0 by rw [h.glue_eq hb]; exact hb) = q i := by
  have hg : h.glue b ≠ 0 := by rw [h.glue_eq hb]; exact hb
  have hn : AgreeNear h.glue (q i) (range b) := by
    refine agreeNear_of_update hg (h.glue_eq hb) ?_
    intro j e
    apply h.glue_eq_of_near ((q i).isBase_range b |>.mpr hb)
    have hs : range b \ range (Function.update b j e) ⊆ {b j} := by
      rintro _ ⟨⟨a,rfl⟩,ha⟩
      by_cases he : a = j
      · exact congrArg b he
      exact (ha ⟨a,Function.update_of_ne he _ _⟩).elim
    exact (ncard_le_ncard hs).trans (by simp)
  have hm := agreeNear_replacement h.glue hg
  symm
  exact AgreeNear.eq hi.weak (replacementMinors_strong _ hg).weak hb
    (fun x hx ↦ (hn x hx).symm.trans (hm x hx))

theorem basisPath_glue_iff (h : Separated q) (hs : ∀ i, (q i).Strong)
    {i : ι} {B : Set E} (hb : (q i).IsBase B) (D : Set E) :
    BasisPath h.glue.IsBase B D ↔ (q i).IsBase D :=
  h.basisPath_glue_iff (hs i).exchange hb D

variable (p : PluckerCoordinates k E r)

/-- Index by the distinct recovered systems to avoid counting a component
once for every ordering of each of its bases. -/
def components : Set (PluckerCoordinates k E r) :=
  range (fun b : {x // p x ≠ 0} ↦ replacementMinors p b.property)

instance components_nonempty : Nonempty (components p) := by
  obtain ⟨x,hx⟩ := p.nonzero
  exact ⟨⟨_,⟨⟨x,hx⟩,rfl⟩⟩⟩

/-- The matrix construction and intrinsic decomposition have the same image. -/
theorem components_eq_componentSet (hp : p.ThreeTerm) : components p = p.componentSet := by
  ext c
  constructor
  · rintro ⟨⟨b,hb⟩,rfl⟩
    exact ⟨_,_,(replacementMinors_eq_component p hp hb).symm⟩
  · rintro ⟨_,⟨x,rfl,hx⟩,rfl⟩
    exact ⟨⟨x,hx⟩,replacementMinors_eq_component p hp hx⟩

/-- Gluing strong members and reconstructing recovers the original set of
systems, with their actual values. -/
theorem components_glue (h : Separated q) (hs : ∀ i, (q i).Strong) :
    components h.glue = range q :=
  (components_eq_componentSet _ (h.threeTerm fun i ↦ (hs i).weak.2)).trans
    (h.componentSet_glue fun i ↦ (hs i).exchange)

theorem components_strong (c : components p) : c.val.Strong := by
  obtain ⟨_,⟨x,hx⟩,rfl⟩ := c
  exact replacementMinors_strong p hx

theorem components_separated (hp : p.ThreeTerm) :
    Separated (fun c : components p ↦ c.val) := by
  rw [components_eq_componentSet p hp]
  exact hp.isDecomposition.separated

theorem glue_components (hp : p.ThreeTerm) : (components_separated p hp).glue = p := by
  have h := components_separated p hp
  apply (h.threeTerm fun c ↦ (components_strong p c).weak.2).eq_of_componentSet_eq hp
  exact (h.componentSet_glue fun c ↦ (components_strong p c).exchange).trans
    (Subtype.range_coe.trans (components_eq_componentSet p hp))

/-- Exact equality of coordinates, including the relative scales of the
components. No finite ground or finite family is required. -/
theorem threeTerm_iff_glue :
    p.ThreeTerm ↔ ∃ (I : Type (max u v)) (_ : Nonempty I)
      (f : I → PluckerCoordinates k E r) (h : Separated f),
      (∀ i, (f i).Strong) ∧ h.glue = p := by
  constructor
  · intro hp
    exact ⟨components p, inferInstance, _, components_separated p hp,
      components_strong p, glue_components p hp⟩
  · rintro ⟨I,hn,f,h,hs,rfl⟩
    exact h.threeTerm fun i ↦ (f i).strong_threeTerm (hs i)

end Applications.Matroid.FieldPlucker
