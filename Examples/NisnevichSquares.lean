import Applications.Geometry.Nisnevich.SmoothExcision
import Examples.NisnevichQuadratic
import Applications.Geometry.MotivicKan

/-! The non-monomorphic quadratic distinguished square, its ordinary excision,
and actual real, complex, empty and disconnected base changes. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Motivic
open AlgebraicGeometry.Nisnevich AlgebraicGeometry.Nisnevich.Quadratic
open Examples.NisnevichQuadratic
namespace Examples.NisnevichSquares
universe uA vA w

instance : IsIso (pullback.fst onePoint leg) := by
  rw [← fiberIso_hom]
  infer_instance

instance : IsIso (pullback.fst (Scheme.ReducedClosed.ι punctured.ι.opensRange.compl) leg) :=
  complement_iso_of_reduced_closed punctured.ι leg onePoint (by
    rw [Scheme.Opens.opensRange_ι]
    change Set.range onePoint = (punctured : Set line)ᶜ
    exact onePoint_range)

/-- The accepted quadratic example, with the full canonical reduced-complement condition. -/
abbrev quadraticSquare := squareOfArrows punctured.ι leg
example : IsDistinguished quadraticSquare := inferInstance
example : Sieve.ofTwoArrows punctured.ι leg ∈ topology line := IsDistinguished.covering quadraticSquare
example : ¬ IsOpenImmersion quadraticSquare.f₃₄ := not_openImmersion

/-- The two rational branches over x=4 prove the etale leg is not a monomorphism. -/
lemma quadratic_not_mono : ¬ Mono leg := by
  intro hm
  let := hm
  let : Algebra (Polynomial ℚ) ℚ := (Polynomial.evalRingHom (4 : ℚ)).toAlgebra
  have hplus : pair.HasMap (2 : ℚ) := by
    constructor <;> norm_num [AlgebraicGeometry.Nisnevich.Quadratic.pair,
      Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
  have hminus : pair.HasMap (-2 : ℚ) := by
    constructor <;> norm_num [AlgebraicGeometry.Nisnevich.Quadratic.pair,
      Polynomial.aeval_def, RingHom.algebraMap_toAlgebra]
  let a := Spec.map (CommRingCat.ofHom (pair.lift 2 hplus).toRingHom)
  let b := Spec.map (CommRingCat.ofHom (pair.lift (-2) hminus).toRingHom)
  have he : a ≫ leg = b ≫ leg := by
    simp only [a, b, leg, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    exact (pair.lift 2 hplus).commutes r |>.trans ((pair.lift (-2) hminus).commutes r).symm
  have he' := Spec.map_injective ((cancel_mono leg).mp he)
  have hr := ConcreteCategory.congr_hom he' pair.X
  change (pair.lift 2 hplus) pair.X = (pair.lift (-2) hminus) pair.X at hr
  rw [StandardEtalePair.lift_X, StandardEtalePair.lift_X] at hr
  norm_num at hr
example (W : line.Opens) (hW : Nonempty W.toScheme) (s : W.toScheme ⟶ V) :
    s ≫ quadraticSquare.f₃₄ ≠ W.ι := no_open_section W hW s

example {A : Type uA} [Category.{vA} A] (F : Schemeᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf topology F) : (quadraticSquare.op.map F).IsPullback :=
  sheaf_excision quadraticSquare F hF

/-- Actual arbitrary geometric base change retains the distinguished property. -/
example {Y : Scheme} (f : Y ⟶ line) :
    IsDistinguished (IsDistinguished.baseChange quadraticSquare f) := inferInstance

instance (b : Bool) : Etale (siteArrows b).left := by
  change Etale (arrows b)
  infer_instance

example : IsDistinguished.baseChange quadraticSquare (𝟙 line) ≅ quadraticSquare :=
  IsDistinguished.baseChangeIdIso quadraticSquare
example {Y Z : Scheme} (f : Y ⟶ line) (g : Z ⟶ Y) :
    IsDistinguished.baseChange quadraticSquare (g ≫ f) ≅
      IsDistinguished.baseChange (IsDistinguished.baseChange quadraticSquare f) g :=
  IsDistinguished.baseChangeCompIso quadraticSquare f g

/-- All four objects lie in the original full smooth finite-presentation category. -/
def siteSquare : Square (SmoothSite (Spec (.of ℚ))) where
  f₁₂ := SmoothSite.Nisnevich.fst (siteArrows true) (siteArrows false)
  f₁₃ := SmoothSite.Nisnevich.snd (siteArrows true) (siteArrows false)
  f₂₄ := siteArrows false
  f₃₄ := siteArrows true
  fac := (SmoothSite.Nisnevich.square (siteArrows true) (siteArrows false)).w

instance : IsDistinguished (siteSquare.map (SmoothSite.Nisnevich.forget _)) where
  openImmersion := inferInstanceAs (IsOpenImmersion punctured.ι)
  etale := inferInstanceAs (Etale leg)
  cartesian := IsPullback.of_hasPullback punctured.ι leg
  complementIso := inferInstanceAs
    (IsIso (pullback.fst (Scheme.ReducedClosed.ι punctured.ι.opensRange.compl) leg))

example {A : Type uA} [Category.{vA} A]
    (F : (SmoothSite (Spec (.of ℚ)))ᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf (SmoothSite.Nisnevich.topology _) F) :
    (siteSquare.op.map F).IsPullback := SmoothSite.Nisnevich.sheaf_excision siteSquare F hF

abbrev realSquare := siteSquare.map (SmoothSite.baseChange realToRational)
abbrev complexSquare := realSquare.map (SmoothSite.baseChange complexToReal)
abbrev directComplexSquare := siteSquare.map (SmoothSite.baseChange (complexToReal ≫ realToRational))
example : IsDistinguished (realSquare.map (SmoothSite.Nisnevich.forget _)) := inferInstance
example : IsDistinguished (complexSquare.map (SmoothSite.Nisnevich.forget _)) := inferInstance
example : IsDistinguished (directComplexSquare.map (SmoothSite.Nisnevich.forget _)) := inferInstance

def complexComparison : directComplexSquare ≅ complexSquare :=
  SmoothSite.Nisnevich.baseChangeComp_square siteSquare realToRational complexToReal

example {A : Type uA} [Category.{vA} A]
    (F : (SmoothSite (Spec (.of ℂ)))ᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf (SmoothSite.Nisnevich.topology _) F) :
    (complexSquare.op.map F).IsPullback := SmoothSite.Nisnevich.sheaf_excision complexSquare F hF

example (P : (SmoothSite (Spec (.of ℂ)))ᵒᵖ ⥤ SSet.{w})
    (hP : ∀ n : SimplexCategoryᵒᵖ, Presheaf.IsSheaf (SmoothSite.Nisnevich.topology _)
      (P ⋙ (evaluation _ _).obj n)) (n : SimplexCategoryᵒᵖ) :
    (complexSquare.op.map (P ⋙ (evaluation _ _).obj n)).IsPullback :=
  SmoothSite.Nisnevich.degreewise_excision complexSquare P hP n

abbrev disconnectedSquare := siteSquare.map (SmoothSite.baseChange foldBase)
example : IsDistinguished (disconnectedSquare.map (SmoothSite.Nisnevich.forget _)) := inferInstance
example (j : Spec (.of ℚ) ⟶ doubledBase) : IsDistinguished
    ((disconnectedSquare.map (SmoothSite.baseChange j)).map (SmoothSite.Nisnevich.forget _)) :=
  inferInstance

abbrev emptyBase : Scheme := Spec (.of (ZMod 1))
def emptyToRational : emptyBase ⟶ Spec (.of ℚ) :=
  Spec.map (CommRingCat.ofHom
    { toFun := fun _ : ℚ ↦ (0 : ZMod 1)
      map_one' := Subsingleton.elim _ _
      map_mul' := fun _ _ ↦ Subsingleton.elim _ _
      map_zero' := rfl
      map_add' := fun _ _ ↦ Subsingleton.elim _ _ })
instance : IsEmpty emptyBase := by
  change IsEmpty (PrimeSpectrum (ZMod 1))
  exact PrimeSpectrum.isEmpty_iff_subsingleton.mpr inferInstance
abbrev emptySquare := siteSquare.map (SmoothSite.baseChange emptyToRational)
example : IsDistinguished (emptySquare.map (SmoothSite.Nisnevich.forget _)) := inferInstance
example : IsEmpty emptySquare.X₄.left := by
  exact Function.isEmpty (pullback.snd target.hom emptyToRational)

/-- The native identity comparison recovers the whole square. -/
example : siteSquare.map (SmoothSite.baseChange (𝟙 (Spec (.of ℚ)))) ≅ siteSquare :=
  SmoothSite.Nisnevich.baseChangeId_square siteSquare

example {A : Type uA} [Category.{vA} A]
    (F : (SmoothSite doubledBase)ᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf (SmoothSite.Nisnevich.topology _) F) :
    (disconnectedSquare.op.map F).IsPullback :=
  SmoothSite.Nisnevich.sheaf_excision disconnectedSquare F hF
example {A : Type uA} [Category.{vA} A]
    (F : (SmoothSite emptyBase)ᵒᵖ ⥤ A)
    (hF : Presheaf.IsSheaf (SmoothSite.Nisnevich.topology _) F) :
    (emptySquare.op.map F).IsPullback :=
  SmoothSite.Nisnevich.sheaf_excision emptySquare F hF

/-- The retained M0/M0K presheaf presentation consumes ordinary degreewise excision.
This premise asserts degreewise sheafhood, not descent of ordinary Kan extension. -/
example (P : Motivic.Interval.Presheaf.{0,w} (Spec (.of ℂ)))
    (hP : ∀ n : SimplexCategoryᵒᵖ, Presheaf.IsSheaf (SmoothSite.Nisnevich.topology _)
      (P ⋙ (evaluation _ _).obj n)) (n : SimplexCategoryᵒᵖ) :
    (complexSquare.op.map (P ⋙ (evaluation _ _).obj n)).IsPullback :=
  SmoothSite.Nisnevich.degreewise_excision complexSquare P hP n
end Examples.NisnevichSquares
