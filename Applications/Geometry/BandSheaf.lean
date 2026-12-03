import Applications.Geometry.PointedMonoidSheaf
import Applications.Matroid.BandLocalization
open CategoryTheory TopologicalSpace PointedMonoidAlgebra PointedMonoidSheaf
open Applications.Matroid.Coefficients
/-! # Pointwise band structure on locally fractional sections

Nullity is tested in the existing prime band localizations. A finite null
relation at a point extends to a neighborhood, retaining all localization
multipliers and repeated summands.
-/
set_option autoImplicit false
noncomputable section
namespace BandSheaf
universe u
variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]

omit [NullRelation B] [Band B] in
theorem matched_near {U : Opens (space B)} (p : PointedMonoidSpectrum.Prime B) (hp : p ∈ U)
    (d : B) {s : Multiset (Sections B U)} {t : Multiset B}
    (h : Multiset.Rel (fun x a => x.val ⟨p,hp⟩ * BandLocalization.of p.complement d =
      BandLocalization.of p.complement a) s t) :
    ∃ W : Opens (space B), p ∈ W ∧ ∃ hWU : W ≤ U,
      ∀ q : W, Multiset.Rel (fun x a => x.val ⟨q.val, hWU q.property⟩ *
        BandLocalization.of q.val.complement d = BandLocalization.of q.val.complement a) s t := by
  induction h with
  | zero => exact ⟨U,hp,le_rfl,fun _ => Multiset.Rel.zero⟩
  | @cons x a s t h ht ih =>
    obtain ⟨V,hpV,hVU,hV⟩ := ih
    obtain ⟨W,hpW,i,j,heq⟩ := eq_near_of_value_eq B
      (x * sectionOf B U d) (sectionOf B U a) p hp hp h
    refine ⟨V ⊓ W, ⟨hpV,hpW⟩, inf_le_left.trans hVU, ?_⟩
    intro q
    apply Multiset.Rel.cons
    · exact congrArg (fun z : Sections B W => z.val ⟨q.val,q.property.2⟩) heq
    · exact hV ⟨q.val,q.property.1⟩

omit [Band B] in
theorem finite_null_neighborhood {U : Opens (space B)}
    (s : Multiset (Sections B U)) (p : PointedMonoidSpectrum.Prime B) (hp : p ∈ U)
    (h : IsNull (s.map (fun x => (x.val ⟨p,hp⟩ : BandLocalization.Carrier p.complement)))) :
    ∃ W : Opens (space B), p ∈ W ∧ ∃ hWU : W ≤ U,
      ∀ q : W, IsNull (s.map (fun x =>
        (x.val ⟨q.val,hWU q.property⟩ : BandLocalization.Carrier q.val.complement))) := by
  obtain ⟨d,t,ht,hr⟩ := h
  have hr' := Multiset.rel_map_left.mp hr
  obtain ⟨W,hpW,hWU,hW⟩ := matched_near p hp d.val hr'
  refine ⟨W ⊓ principalOpen B d.val, ⟨hpW,d.property⟩, inf_le_left.trans hWU, ?_⟩
  intro q
  refine ⟨⟨d.val,q.property.2⟩,t,ht,?_⟩
  exact Multiset.rel_map_left.mpr (hW ⟨q.val,q.property.1⟩)


def PointwiseNull {U : Opens (space B)} (s : Multiset (Sections B U)) : Prop :=
  ∀ p : U, IsNull (s.map (fun x => (x.val p : BandLocalization.Carrier p.val.complement)))

omit [Band B] in
theorem pointwiseNull_restrict {U V : Opens (space B)} (i : U ⟶ V)
    (s : Multiset (Sections B V)) (h : PointwiseNull s) :
    PointwiseNull (s.map (restrict B i)) := by
  intro p
  erw [Multiset.map_map]
  exact h ⟨p.val,i.le p.property⟩

omit [Band B] in
theorem finite_null_neighborhood_restrict {U : Opens (space B)}
    (s : Multiset (Sections B U)) (p : PointedMonoidSpectrum.Prime B) (hp : p ∈ U)
    (h : IsNull (s.map (fun x => (x.val ⟨p,hp⟩ : BandLocalization.Carrier p.complement)))) :
    ∃ (W : Opens (space B)) (_ : p ∈ W) (i : W ⟶ U),
      PointwiseNull (s.map (restrict B i)) := by
  obtain ⟨W,hpW,hWU,hW⟩ := finite_null_neighborhood s p hp h
  exact ⟨W,hpW,homOfLE hWU,by intro q; erw [Multiset.map_map]; exact hW q⟩



/-- The section null relation is independently defined pointwise. -/
instance sectionsNullRelation (U : Opens (space B)) : NullRelation (Sections B U) :=
  ⟨PointwiseNull⟩

/-- Evaluation uses the band-localization wrapper, rather than a ring relation. -/
def evaluation (U : Opens (space B)) (p : U) :
    Hom (Sections B U) (BandLocalization.Carrier p.val.complement) where
  __ := PointedMonoidSheaf.evaluation B U p
  map_null h := h p

/-- Pointwise nullity makes the existing section monoid a band. -/
instance sectionsBand (U : Opens (space B)) : Band (Sections B U) where
  empty p := null_empty
  zero_cons s := by
    constructor
    · intro h p
      have hp := h p
      erw [Multiset.map_cons] at hp
      exact (null_zero_cons _).mp hp
    · intro h p
      erw [Multiset.map_cons]
      exact (null_zero_cons _).mpr (h p)
  add hs ht p := by
    erw [Multiset.map_add]
    exact Band.add (hs p) (ht p)
  scale a {s} hs p := by
    have h := Band.scale (F := BandLocalization.Carrier p.val.complement) (a.val p) (hs p)
    erw [Multiset.map_map] at h ⊢
    exact h
  unique_partner s := by
    refine ⟨sectionOf B U (Band.negative 1) * s, ?_, ?_⟩
    · intro p
      exact BandLocalization.null_pair p.val.complement (s.val p)
    · intro t ht
      apply Subtype.ext
      funext p
      exact BandLocalization.partner_unique p.val.complement (ht p)

/-- Restriction preserves the independently defined null relation. -/
def restriction {U V : Opens (space B)} (i : U ⟶ V) :
    Hom (Sections B V) (Sections B U) where
  __ := restrict B i
  map_null h := pointwiseNull_restrict i _ h

/-- Constants preserve every source null sum. -/
def constant (U : Opens (space B)) : Hom B (Sections B U) where
  __ := sectionOf B U
  map_null h p := by
    erw [Multiset.map_map]
    exact BandLocalization.null_of p.val.complement h

omit [Band B] in
/-- Even the empty cover enforces the unique null relation on the empty open. -/
theorem empty_null (s : Multiset (Sections B ⊥)) : IsNull s :=
  fun p => False.elim p.property

omit [Band B] in
/-- Nullity is local for any cover of an open, including the empty cover. -/
theorem null_of_cover {U : Opens (space B)} {ι : Type*}
    (V : ι → Opens (space B)) (i : ∀ j, V j ⟶ U)
    (cover : ∀ p : U, ∃ j, p.val ∈ V j)
    (s : Multiset (Sections B U))
    (h : ∀ j, IsNull (s.map (restriction (i j)))) : IsNull s := by
  intro p
  obtain ⟨j,hp⟩ := cover p
  have hn := h j ⟨p.val,hp⟩
  erw [Multiset.map_map] at hn
  exact hn

end BandSheaf
