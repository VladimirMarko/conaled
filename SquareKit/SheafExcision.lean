import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
/-! Ordinary sheaf excision from a binary cover and its diagonal/open self-overlap cover.
The coefficient object and hom universes are independent of the site. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v uA vA
namespace SquareKit.SheafExcision
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A : Type uA} [Category.{vA} A]
variable (sq : Square C) (hp : sq.IsPullback)
variable {D O : C} (v₁ v₂ : D ⟶ sq.X₃) (d : sq.X₃ ⟶ D)
  (o : O ⟶ D) (u₀ : O ⟶ sq.X₂)
  (hd₁ : d ≫ v₁ = 𝟙 _) (hd₂ : d ≫ v₂ = 𝟙 _)
  (hv : v₁ ≫ sq.f₃₄ = v₂ ≫ sq.f₃₄)
  (hu : u₀ ≫ sq.f₂₄ = o ≫ v₁ ≫ sq.f₃₄)
variable {F : Cᵒᵖ ⥤ A} (hF : Presheaf.IsSheaf J F)

include hp hF hd₁ hd₂ hv hu in
/-- Cross-overlap matching gives self-matching after checking the actual self-overlap cover. -/
lemma self_compatible
    (hc : Sieve.ofTwoArrows d o ∈ J D)
    {E : A} (u : E ⟶ F.obj (op sq.X₂)) (v : E ⟶ F.obj (op sq.X₃))
    (huv : u ≫ F.map sq.f₁₂.op = v ≫ F.map sq.f₁₃.op) :
    v ≫ F.map v₁.op = v ≫ F.map v₂.op := by
  apply hF.hom_ext_ofArrows _ hc
  rintro (_ | _)
  · simp [← F.map_comp, ← op_comp, hd₁, hd₂]
  · have he₁ : u₀ ≫ sq.f₂₄ = (o ≫ v₁) ≫ sq.f₃₄ := by simpa [Category.assoc] using hu
    have he₂ : u₀ ≫ sq.f₂₄ = (o ≫ v₂) ≫ sq.f₃₄ := by
      exact he₁.trans (by simpa only [Category.assoc] using o ≫= hv)
    obtain ⟨l₁, h₁, h₂⟩ := PullbackCone.IsLimit.lift' hp.isLimit u₀ (o ≫ v₁) he₁
    obtain ⟨l₂, h₃, h₄⟩ := PullbackCone.IsLimit.lift' hp.isLimit u₀ (o ≫ v₂) he₂
    dsimp only [Square.pullbackCone, PullbackCone.mk_fst, PullbackCone.mk_snd] at h₁ h₂ h₃ h₄
    have e₁ := huv =≫ F.map l₁.op
    have e₂ := huv =≫ F.map l₂.op
    simp only [Category.assoc, ← F.map_comp, ← op_comp, h₁, h₂] at e₁
    simp only [Category.assoc, ← F.map_comp, ← op_comp, h₃, h₄] at e₂
    simpa [Category.assoc, ← F.map_comp, ← op_comp] using e₁.symm.trans e₂

include hp hF hd₁ hd₂ hv hu in
/-- Construct the sheaf pullback cone from both covering families. -/
lemma excision_of_self_overlap [Mono sq.f₂₄] (hD : IsPullback v₁ v₂ sq.f₃₄ sq.f₃₄)
    (hcover : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (hc : Sieve.ofTwoArrows d o ∈ J D) :
    (sq.op.map F).IsPullback := by
  apply Square.IsPullback.mk
  refine PullbackCone.IsLimit.mk _
    (fun s ↦ hF.amalgamateOfArrows _ hcover
      (fun j ↦ WalkingPair.casesOn j s.fst s.snd)
      (fun W ↦ by
        rintro (_ | _) (_ | _) a b fac
        · obtain rfl : a = b := (cancel_mono sq.f₂₄).mp fac
          rfl
        · obtain ⟨l, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hp.isLimit a b fac
          simpa [Category.assoc] using s.condition =≫ F.map l.op
        · obtain ⟨l, rfl, rfl⟩ := PullbackCone.IsLimit.lift' hp.isLimit b a fac.symm
          simpa [Category.assoc] using s.condition.symm =≫ F.map l.op
        · change a ≫ sq.f₃₄ = b ≫ sq.f₃₄ at fac
          have h := self_compatible sq hp v₁ v₂ d o u₀ hd₁ hd₂ hv hu hF hc s.fst s.snd s.condition
          obtain ⟨l, hl₁, hl₂⟩ := PullbackCone.IsLimit.lift' hD.isLimit a b fac
          change l ≫ v₁ = a at hl₁
          change l ≫ v₂ = b at hl₂
          have he := h =≫ F.map l.op
          simpa only [Category.assoc, ← F.map_comp, ← op_comp, hl₁, hl₂] using he))
    (fun _ ↦ ?_) (fun _ ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)
  · exact hF.amalgamateOfArrows_map _ _ _ _ WalkingPair.left
  · exact hF.amalgamateOfArrows_map _ _ _ _ WalkingPair.right
  · apply hF.hom_ext_ofArrows _ hcover
    rintro (_ | _)
    · rw [hF.amalgamateOfArrows_map _ _ _ _ WalkingPair.left]
      exact hm₁
    · rw [hF.amalgamateOfArrows_map _ _ _ _ WalkingPair.right]
      exact hm₂

include hp hF in
/-- The chosen-pullback specialization. Only these two pullbacks are required. -/
lemma excision [Mono sq.f₂₄] [HasPullback sq.f₃₄ sq.f₃₄]
    [HasPullback sq.f₂₄ (pullback.fst sq.f₃₄ sq.f₃₄ ≫ sq.f₃₄)]
    (hcover : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ J sq.X₄)
    (hc : Sieve.ofTwoArrows (pullback.diagonal sq.f₃₄)
      (pullback.snd sq.f₂₄ (pullback.fst sq.f₃₄ sq.f₃₄ ≫ sq.f₃₄)) ∈ J (pullback sq.f₃₄ sq.f₃₄)) :
    (sq.op.map F).IsPullback := by
  exact excision_of_self_overlap sq hp (pullback.fst _ _) (pullback.snd _ _)
    (pullback.diagonal _) (pullback.snd _ _) (pullback.fst _ _)
    (by simp) (by simp) pullback.condition pullback.condition hF
    (IsPullback.of_hasPullback _ _) hcover hc
end SquareKit.SheafExcision
