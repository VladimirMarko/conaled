import Applications.Geometry.Nisnevich.ReducedClosed
import Applications.Geometry.Nisnevich.Topology
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square

/-! Nisnevich distinguished squares, arbitrary base change and the actual self-overlap cover. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry.Nisnevich
open Scheme.ReducedClosed
universe u

/-- The geometric conditions on a distinguished square. The complement uses its
canonical reduced structure, and the projection from its actual fiber is invertible. -/
class IsDistinguished (sq : Square Scheme.{u}) : Prop where
  [openImmersion : IsOpenImmersion sq.f₂₄]
  [etale : Etale sq.f₃₄]
  cartesian : sq.IsPullback
  [complementIso : IsIso (pullback.fst (ι sq.f₂₄.opensRange.compl) sq.f₃₄)]
attribute [instance] IsDistinguished.openImmersion IsDistinguished.etale IsDistinguished.complementIso

/-- The chosen cartesian square of a pair of arrows. -/
def squareOfArrows {U V X : Scheme.{u}} (i : U ⟶ X) (p : V ⟶ X) : Square Scheme.{u} where
  f₁₂ := pullback.fst i p
  f₁₃ := pullback.snd i p
  f₂₄ := i
  f₃₄ := p
  fac := pullback.condition

instance {U V X : Scheme.{u}} (i : U ⟶ X) (p : V ⟶ X)
    [IsOpenImmersion i] [Etale p] [IsIso (pullback.fst (ι i.opensRange.compl) p)] :
    IsDistinguished (squareOfArrows i p) where
  openImmersion := ‹IsOpenImmersion i›
  etale := ‹Etale p›
  complementIso := ‹IsIso (pullback.fst (ι i.opensRange.compl) p)›
  cartesian := IsPullback.of_hasPullback i p

/-- A reduced closed complement with the same support supplies the canonical fiber condition. -/
lemma complement_iso_of_reduced_closed {U V X Z : Scheme.{u}}
    (i : U ⟶ X) (p : V ⟶ X) [IsOpenImmersion i]
    (j : Z ⟶ X) [IsClosedImmersion j] [IsReduced Z]
    [IsIso (pullback.fst j p)] (h : Set.range j = i.opensRange.compl) :
    IsIso (pullback.fst (ι i.opensRange.compl) p) := by
  let e := ofClosedImmersionIso i.opensRange.compl j h
  let m := pullback.map j p (ι i.opensRange.compl) p e.hom (𝟙 _) (𝟙 _)
    (by simp [e]) (by simp)
  have hm : IsIso m := by dsimp [m]; infer_instance
  have he : inv m ≫ pullback.fst j p ≫ e.hom = pullback.fst (ι i.opensRange.compl) p := by
    apply (cancel_epi m).mp
    simp [m]
  rw [← he]
  infer_instance

section Geometry
variable {U V X Y : Scheme.{u}} (i : U ⟶ X) (p : V ⟶ X) [IsOpenImmersion i]
variable [IsIso (pullback.fst (ι i.opensRange.compl) p)]

/-- The two legs lift every field-valued point. -/
lemma distinguished_field_lift (K : Type u) [Field K] (a : Spec (.of K) ⟶ X) :
    (∃ b, b ≫ i = a) ∨ (∃ b, b ≫ p = a) := by
  classical
  by_cases ha : a (⊥ : PrimeSpectrum K) ∈ i.opensRange
  · left
    have hr : Set.range a ⊆ Set.range i := by
      rintro _ ⟨x, rfl⟩
      have he : x = (⊥ : PrimeSpectrum K) := Subsingleton.elim _ _
      change a x ∈ i.opensRange
      simpa only [he] using ha
    exact ⟨IsOpenImmersion.lift i a hr, IsOpenImmersion.lift_fac i a hr⟩
  · right
    have hr : Set.range a ⊆ i.opensRange.compl := by
      rintro _ ⟨x, rfl⟩
      change a x ∉ i.opensRange
      simpa only [Subsingleton.elim x (⊥ : PrimeSpectrum K)] using ha
    let c := lift i.opensRange.compl a hr
    refine ⟨c ≫ inv (pullback.fst (ι i.opensRange.compl) p) ≫
      pullback.snd (ι i.opensRange.compl) p, ?_⟩
    rw [Category.assoc, Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
    exact lift_ι _ _ _

/-- Complement fibers remain invertible after any factorization through the complement. -/
lemma pullback_iso_after_factor {Z T : Scheme.{u}} (j : Z ⟶ X)
    [IsIso (pullback.fst j p)] (f : Y ⟶ X)
    (k : T ⟶ Y) (c : T ⟶ Z) (h : k ≫ f = c ≫ j) :
    IsIso (pullback.fst k (pullback.fst f p)) := by
  let e : pullback k (pullback.fst f p) ≅ pullback c (pullback.fst j p) :=
    pullbackRightPullbackFstIso f p k ≪≫ pullback.congrHom h rfl ≪≫
      (pullbackRightPullbackFstIso j p c).symm
  have he : e.hom ≫ pullback.fst c (pullback.fst j p) =
      pullback.fst k (pullback.fst f p) := by simp [e]
  rw [← he]
  infer_instance

/-- Unique lifts over a complement with invertible fiber. -/
lemma unique_lift_over_closed {T Z : Scheme.{u}} (j : Z ⟶ X)
    [IsIso (pullback.fst j p)] (c : T ⟶ Z)
    (a b : T ⟶ V) (ha : c ≫ j = a ≫ p) (hb : c ≫ j = b ≫ p) : a = b := by
  have he : pullback.lift c a ha = pullback.lift c b hb := by
    apply (cancel_mono (pullback.fst j p)).mp
    simp
  simpa using he =≫ pullback.snd j p

/-- The actual self-overlap lifts through the diagonal or the open part. -/
lemma overlap_field_lift (K : Type u) [Field K] (a : Spec (.of K) ⟶ pullback p p) :
    (∃ b, b ≫ pullback.diagonal p = a) ∨
    (∃ b, b ≫ pullback.snd i (pullback.fst p p ≫ p) = a) := by
  classical
  let g := a ≫ pullback.fst p p ≫ p
  by_cases hg : g (⊥ : PrimeSpectrum K) ∈ i.opensRange
  · right
    have hr : Set.range g ⊆ Set.range i := by
      rintro _ ⟨x, rfl⟩
      change g x ∈ i.opensRange
      simpa only [Subsingleton.elim x (⊥ : PrimeSpectrum K)] using hg
    exact ⟨pullback.lift (IsOpenImmersion.lift i g hr) a
      (IsOpenImmersion.lift_fac i g hr), pullback.lift_snd _ _ _⟩
  · left
    have hr : Set.range g ⊆ i.opensRange.compl := by
      rintro _ ⟨x, rfl⟩
      change g x ∉ i.opensRange
      simpa only [Subsingleton.elim x (⊥ : PrimeSpectrum K)] using hg
    let c := lift i.opensRange.compl g hr
    have hc : c ≫ ι i.opensRange.compl = g := lift_ι _ _ _
    have he : a ≫ pullback.fst p p = a ≫ pullback.snd p p :=
      unique_lift_over_closed p (ι i.opensRange.compl) c _ _
        (by simpa [g, Category.assoc] using hc)
        (hc.trans (by simpa only [g, Category.assoc] using
          a ≫= pullback.condition (f := p) (g := p)))
    refine ⟨a ≫ pullback.fst p p, ?_⟩
    apply pullback.hom_ext
    · simp
    · simpa using he

lemma distinguished_cover [Etale p] :
    Presieve.ofArrows (pairFunction U V) (fun k ↦ WalkingPair.casesOn k i p) ∈ precoverage X := by
  rw [← IsCover, cover_iff_fieldLifting]
  refine ⟨fun K _ a ↦ ?_, ?_⟩
  · rcases distinguished_field_lift i p K a with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨WalkingPair.left, b, hb⟩
    · exact ⟨WalkingPair.right, b, hb⟩
  · rintro (_ | _) <;> infer_instance

lemma overlap_cover [Etale p] :
    Sieve.ofTwoArrows (pullback.diagonal p)
      (pullback.snd i (pullback.fst p p ≫ p)) ∈ topology (pullback p p) := by
  apply covering_sieve
  rw [cover_iff_fieldLifting]
  refine ⟨fun K _ a ↦ ?_, ?_⟩
  · rcases overlap_field_lift i p K a with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨WalkingPair.left, b, hb⟩
    · exact ⟨WalkingPair.right, b, hb⟩
  · rintro (_ | _) <;> infer_instance

/-- The actual comparison from the new reduced complement, with no commuting-reduction claim. -/
def complementBaseChangeMap (f : Y ⟶ X) :
    scheme (pullback.fst f i).opensRange.compl ⟶ scheme i.opensRange.compl :=
  lift i.opensRange.compl (ι (pullback.fst f i).opensRange.compl ≫ f) (by
    rintro _ ⟨x, rfl⟩
    have hx := x.property
    change x.val ∉ (pullback.fst f i).opensRange at hx
    change f x.val ∉ i.opensRange
    simpa only [Scheme.Hom.opensRange_pullbackFst, Scheme.Hom.mem_preimage] using hx)

@[reassoc (attr := simp)]
lemma complementBaseChangeMap_ι (f : Y ⟶ X) :
    complementBaseChangeMap i f ≫ ι i.opensRange.compl =
      ι (pullback.fst f i).opensRange.compl ≫ f := lift_ι _ _ _

instance complement_baseChange_isIso (f : Y ⟶ X) :
    IsIso (pullback.fst (ι (pullback.fst f i).opensRange.compl) (pullback.fst f p)) :=
  pullback_iso_after_factor p (ι i.opensRange.compl) f _ (complementBaseChangeMap i f)
    (complementBaseChangeMap_ι i f).symm


/-- Pullback open immersions have the actual inverse-image open range. -/
lemma opensRange_of_isPullback {U' : Scheme.{u}} (i' : U' ⟶ Y)
    [IsOpenImmersion i'] (a : U' ⟶ U) (f : Y ⟶ X) (h : IsPullback i' a f i) :
    i'.opensRange = f ⁻¹ᵁ i.opensRange := by
  apply TopologicalSpace.Opens.ext
  change Set.range i' = f ⁻¹' Set.range i
  have hr : Set.range h.isoPullback.hom = Set.univ := Set.range_eq_univ.mpr (fun y ↦
    ⟨h.isoPullback.inv y, by change (h.isoPullback.inv ≫ h.isoPullback.hom) y = y; simp⟩)
  rw [← h.isoPullback_hom_fst, Scheme.Hom.comp_base, TopCat.coe_comp,
    Set.range_comp, hr, Set.image_univ, Scheme.Pullback.range_fst]

/-- Complement isomorphisms transfer to any actual pullback presentation. -/
lemma complement_iso_of_isPullback {U' V' : Scheme.{u}}
    (i' : U' ⟶ Y) (p' : V' ⟶ Y) [IsOpenImmersion i']
    (a : U' ⟶ U) (b : V' ⟶ V) (f : Y ⟶ X)
    (hi : IsPullback i' a f i) (hp : IsPullback p' b f p) :
    IsIso (pullback.fst (ι i'.opensRange.compl) p') := by
  let c : scheme i'.opensRange.compl ⟶ scheme i.opensRange.compl :=
    lift i.opensRange.compl (ι i'.opensRange.compl ≫ f) (by
      rintro _ ⟨x, rfl⟩
      have hx : x.val ∉ i'.opensRange := x.property
      change f x.val ∉ i.opensRange
      simpa only [opensRange_of_isPullback i i' a f hi, Scheme.Hom.mem_preimage] using hx)
  have h : c ≫ ι i.opensRange.compl = ι i'.opensRange.compl ≫ f := lift_ι _ _ _
  have : IsIso (pullback.fst (ι i'.opensRange.compl) (pullback.fst f p)) :=
    pullback_iso_after_factor p (ι i.opensRange.compl) f _ c h.symm
  let e := pullback.map (ι i'.opensRange.compl) p' (ι i'.opensRange.compl)
    (pullback.fst f p) (𝟙 _) hp.isoPullback.hom (𝟙 _)
      (by simp) (by simp)
  have he : e ≫ pullback.fst _ _ = pullback.fst (ι i'.opensRange.compl) p' := by simp [e]
  rw [← he]
  infer_instance

end Geometry

namespace IsDistinguished
variable (sq : Square Scheme.{u}) [IsDistinguished sq]
lemma covering : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ topology sq.X₄ :=
  covering_sieve (distinguished_cover sq.f₂₄ sq.f₃₄)
lemma self_overlap_covering : Sieve.ofTwoArrows (pullback.diagonal sq.f₃₄)
    (pullback.snd sq.f₂₄ (pullback.fst sq.f₃₄ sq.f₃₄ ≫ sq.f₃₄)) ∈
      topology (pullback sq.f₃₄ sq.f₃₄) := overlap_cover sq.f₂₄ sq.f₃₄

/-- Base change uses actual scheme pullbacks for both legs and their intersection. -/
def baseChange {Y : Scheme.{u}} (f : Y ⟶ sq.X₄) : Square Scheme.{u} :=
  squareOfArrows (pullback.fst f sq.f₂₄) (pullback.fst f sq.f₃₄)

instance {Y : Scheme.{u}} (f : Y ⟶ sq.X₄) : IsDistinguished (baseChange sq f) := by
  dsimp only [baseChange]
  infer_instance

/-- The chosen geometric identity base change recovers all four objects and arrows. -/
def baseChangeIdIso : baseChange sq (𝟙 sq.X₄) ≅ sq := by
  let e₂ : pullback (𝟙 sq.X₄) sq.f₂₄ ≅ sq.X₂ := asIso (pullback.snd _ _)
  let e₃ : pullback (𝟙 sq.X₄) sq.f₃₄ ≅ sq.X₃ := asIso (pullback.snd _ _)
  let m := pullback.map (pullback.fst (𝟙 sq.X₄) sq.f₂₄)
    (pullback.fst (𝟙 sq.X₄) sq.f₃₄) sq.f₂₄ sq.f₃₄ e₂.hom e₃.hom (𝟙 _)
      (by simp [e₂, ← pullback.condition]) (by simp [e₃, ← pullback.condition])
  let e₁ := asIso m ≪≫ (IsDistinguished.cartesian (sq := sq)).isoPullback.symm
  exact Square.isoMk e₁ e₂ e₃ (Iso.refl _)
    (by simp [baseChange, squareOfArrows, e₁, m])
    (by simp [baseChange, squareOfArrows, e₁, m])
    (by simp [baseChange, squareOfArrows, e₂, ← pullback.condition])
    (by simp [baseChange, squareOfArrows, e₃, ← pullback.condition])

/-- The chosen one-stage and two-stage geometric pullbacks identify as entire squares. -/
def baseChangeCompIso {Y Z : Scheme.{u}} (f : Y ⟶ sq.X₄) (g : Z ⟶ Y) :
    baseChange sq (g ≫ f) ≅ baseChange (baseChange sq f) g := by
  let e₂ := (pullbackRightPullbackFstIso f sq.f₂₄ g).symm
  let e₃ := (pullbackRightPullbackFstIso f sq.f₃₄ g).symm
  let m := pullback.map (pullback.fst (g ≫ f) sq.f₂₄) (pullback.fst (g ≫ f) sq.f₃₄)
    (pullback.fst g (pullback.fst f sq.f₂₄)) (pullback.fst g (pullback.fst f sq.f₃₄))
      e₂.hom e₃.hom (𝟙 _) (by simp [e₂]) (by simp [e₃])
  exact Square.isoMk (asIso m) e₂ e₃ (Iso.refl _)
    (by simp [baseChange, squareOfArrows, m])
    (by simp [baseChange, squareOfArrows, m])
    (by simp [baseChange, squareOfArrows, e₂])
    (by simp [baseChange, squareOfArrows, e₃])

/-- Transport through an actual cartesian cube. The three side pullbacks are geometric inputs;
cartesianness and the complement condition of the new square are conclusions. -/
lemma of_baseChange (sq' : Square Scheme.{u}) (t : sq' ⟶ sq)
    (h₁₂ : IsPullback sq'.f₁₂ t.τ₁ t.τ₂ sq.f₁₂)
    (h₂₄ : IsPullback sq'.f₂₄ t.τ₂ t.τ₄ sq.f₂₄)
    (h₃₄ : IsPullback sq'.f₃₄ t.τ₃ t.τ₄ sq.f₃₄) : IsDistinguished sq' := by
  let : IsOpenImmersion sq'.f₂₄ := MorphismProperty.of_isPullback h₂₄.flip (inferInstance : IsOpenImmersion sq.f₂₄)
  let : Etale sq'.f₃₄ := MorphismProperty.of_isPullback h₃₄.flip (inferInstance : Etale sq.f₃₄)
  have hc := h₁₂.paste_vert (IsDistinguished.cartesian (sq := sq))
  rw [← t.comm₁₃, ← t.comm₂₄] at hc
  exact { cartesian := hc.of_bot sq'.fac h₃₄
          complementIso := complement_iso_of_isPullback sq.f₂₄ sq.f₃₄ sq'.f₂₄ sq'.f₃₄
            t.τ₂ t.τ₃ t.τ₄ h₂₄ h₃₄ }
end IsDistinguished
end AlgebraicGeometry.Nisnevich
