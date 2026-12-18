import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! Gluing from binary excision, with selective pullbacks for changes of base. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w

namespace SquareKit.SheafExcision
variable {C : Type u} [Category.{v} C]

/-- A matching family already agrees on every overlap, including the self-overlaps.
Only its restrictions along the two legs are needed to construct the amalgamation. -/
lemma isSheafFor_of_excision (sq : Square C) (P : Cᵒᵖ ⥤ Type w)
    (h : (sq.op.map P).IsPullback) :
    Presieve.IsSheafFor P (Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄).arrows := by
  intro x hx
  have hi : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ sq.f₂₄ := Sieve.ofArrows_mk _ _ WalkingPair.left
  have hp : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ sq.f₃₄ := Sieve.ofArrows_mk _ _ WalkingPair.right
  obtain ⟨t, ht, ht'⟩ := Types.exists_of_isPullback h (x _ hi) (x _ hp)
    (hx sq.f₁₂ sq.f₁₃ hi hp sq.fac)
  refine ⟨t, ?_, fun y hy ↦ Types.ext_of_isPullback h
    ((hy _ hi).trans ht.symm) ((hy _ hp).trans ht'.symm)⟩
  have hs := (Presieve.compatible_iff_sieveCompatible x).mp hx
  intro Z g hg
  obtain ⟨k, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
  cases k
  · change P.map (a ≫ sq.f₂₄).op t = _
    rw [op_comp, P.map_comp, types_comp_apply]
    exact (congrArg (P.map a.op) ht).trans (hs _ a hi).symm
  · change P.map (a ≫ sq.f₃₄).op t = _
    rw [op_comp, P.map_comp, types_comp_apply]
    exact (congrArg (P.map a.op) ht').trans (hs _ a hp).symm

/-- Pull back a binary generating sieve using just the two given cartesian squares. -/
lemma pullback_pair {X Y U V U' V' : C} {f : Y ⟶ X} {i : U ⟶ X} {p : V ⟶ X}
    {i' : U' ⟶ Y} {p' : V' ⟶ Y} {a : U' ⟶ U} {b : V' ⟶ V}
    (hi : IsPullback i' a f i) (hp : IsPullback p' b f p) :
    (Sieve.ofTwoArrows i p).pullback f = Sieve.ofTwoArrows i' p' := by
  ext Z g
  change Sieve.ofTwoArrows i p (g ≫ f) ↔ _
  rw [Sieve.mem_ofArrows_iff, Sieve.mem_ofArrows_iff]
  constructor
  · rintro ⟨(_ | _), k, e⟩
    · exact ⟨.left, hi.lift g k e, (hi.lift_fst _ _ _).symm⟩
    · exact ⟨.right, hp.lift g k e, (hp.lift_fst _ _ _).symm⟩
  · rintro ⟨(_ | _), k, rfl⟩
    · exact ⟨.left, k ≫ a, by simp [hi.w]⟩
    · exact ⟨.right, k ≫ b, by simp [hp.w]⟩
end SquareKit.SheafExcision
