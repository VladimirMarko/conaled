import Mathlib.CategoryTheory.Sites.Types
import Mathlib.CategoryTheory.Sites.MayerVietorisSquare
/-! A native representable sheaf on types rejects excision from cross-matching alone.
The empty/two-point cover has a genuine self-overlap obstruction. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Opposite
namespace Examples.SheafExcisionControl
abbrev sq : Square (Type 0) where
  X₁ := Empty
  X₂ := Empty
  X₃ := Bool
  X₄ := PUnit
  f₁₂ := 𝟙 _
  f₁₃ := ↾Empty.elim
  f₂₄ := ↾Empty.elim
  f₃₄ := ↾fun _ ↦ PUnit.unit
  fac := by ext x
example : sq.IsPullback := by
  apply Square.IsPullback.mk
  exact (Types.isPullback_iff _ _ _ _).mpr
    ⟨sq.fac, fun x ↦ x.elim, fun x ↦ x.elim⟩ |>.isLimit
example : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ typesGrothendieckTopology PUnit := by
  intro x
  exact ⟨Bool, ↾fun _ : PUnit ↦ false, sq.f₃₄,
    Presieve.ofArrows.mk WalkingPair.right, by ext⟩
abbrev F : (Type 0)ᵒᵖ ⥤ Type 0 := yoneda.obj Bool
example : Presheaf.IsSheaf typesGrothendieckTopology F := Presheaf.isSheaf_yoneda'
abbrev u : F.obj (op Empty) := ↾Empty.elim
abbrev v : F.obj (op Bool) := 𝟙 Bool
example : F.map sq.f₁₂.op u = F.map sq.f₁₃.op v := by
  change sq.f₁₂ ≫ u = sq.f₁₃ ≫ v
  ext x
  exact Empty.elim x
lemma no_glue : ¬ ∃ x : F.obj (op PUnit), F.map sq.f₃₄.op x = v := by
  rintro ⟨x, h⟩
  change PUnit ⟶ Bool at x
  have h₀ : x PUnit.unit = false := ConcreteCategory.congr_hom h false
  have h₁ : x PUnit.unit = true := ConcreteCategory.congr_hom h true
  exact Bool.false_ne_true (h₀.symm.trans h₁)
example : ¬ (sq.op.map F).IsPullback := by
  intro h
  have hmatch : F.map sq.f₁₂.op u = F.map sq.f₁₃.op v := by
    change sq.f₁₂ ≫ u = sq.f₁₃ ≫ v
    ext x
    exact Empty.elim x
  obtain ⟨x, hx⟩ := (Types.isPullback_iff _ _ _ _).mp
    (show IsPullback (F.map sq.f₂₄.op) (F.map sq.f₃₄.op)
      (F.map sq.f₁₂.op) (F.map sq.f₁₃.op) from ⟨⟨(sq.op.map F).fac⟩, ⟨h.isLimit⟩⟩) |>.2.2 u v hmatch
  exact no_glue ⟨x, hx.2⟩

/-- The two restrictions on the actual self-overlap are distinct. -/
lemma self_overlap_mismatch :
    F.map (pullback.fst sq.f₃₄ sq.f₃₄).op v ≠ F.map (pullback.snd sq.f₃₄ sq.f₃₄).op v := by
  intro h
  change pullback.fst sq.f₃₄ sq.f₃₄ ≫ (𝟙 Bool) = pullback.snd sq.f₃₄ sq.f₃₄ ≫ (𝟙 Bool) at h
  simp only [Category.comp_id] at h
  let l : PUnit ⟶ pullback sq.f₃₄ sq.f₃₄ :=
    pullback.lift (↾fun _ : PUnit ↦ false) (↾fun _ : PUnit ↦ true) (by ext)
  have he : (↾fun _ : PUnit ↦ false) = (↾fun _ : PUnit ↦ true) := by
    simpa [l] using l ≫= h
  exact Bool.false_ne_true (ConcreteCategory.congr_hom he PUnit.unit)
end Examples.SheafExcisionControl
