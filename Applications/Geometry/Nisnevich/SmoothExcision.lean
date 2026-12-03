import Applications.Geometry.Nisnevich.Excision
import Applications.Geometry.Nisnevich.BaseChange

/-! Distinguished-square excision on the full smooth finite-presentation site.
The self-overlap and its open part are constructed by selective etale pullbacks. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
universe u uA vA w
variable {S : Scheme.{u}} (sq : Square (Motivic.SmoothSite S))
variable [AlgebraicGeometry.Nisnevich.IsDistinguished (sq.map (forget S))]

instance : IsOpenImmersion sq.f₂₄.left :=
  inferInstanceAs (IsOpenImmersion (sq.map (forget S)).f₂₄)
instance : Etale sq.f₃₄.left := inferInstanceAs (Etale (sq.map (forget S)).f₃₄)

lemma cartesian : sq.IsPullback :=
  IsPullback.of_map_of_faithful (forget S)
    (AlgebraicGeometry.Nisnevich.IsDistinguished.cartesian (sq := sq.map (forget S)))

/-- The selected self-overlap, whose underlying scheme is the actual scheme pullback. -/
abbrev selfObject := coverPullback sq.f₃₄ sq.f₃₄
abbrev selfFst : selfObject sq ⟶ sq.X₃ := fst sq.f₃₄ sq.f₃₄
abbrev selfSnd : selfObject sq ⟶ sq.X₃ := snd sq.f₃₄ sq.f₃₄

def selfDiagonal : sq.X₃ ⟶ selfObject sq :=
  MorphismProperty.Over.homMk (pullback.diagonal sq.f₃₄.left) (by
    change pullback.diagonal sq.f₃₄.left ≫ pullback.fst _ _ ≫ sq.X₃.hom = sq.X₃.hom
    simp)

/-- The open part of the self-overlap remains an actual smooth finite-presentation object. -/
abbrev overlapObject := coverPullback sq.f₂₄ (selfFst sq ≫ sq.f₃₄)
abbrev overlapMap : overlapObject sq ⟶ selfObject sq := fst sq.f₂₄ (selfFst sq ≫ sq.f₃₄)
abbrev overlapToOpen : overlapObject sq ⟶ sq.X₂ := snd sq.f₂₄ (selfFst sq ≫ sq.f₃₄)

lemma covering : Sieve.ofTwoArrows sq.f₂₄ sq.f₃₄ ∈ topology S sq.X₄ := by
  apply Precoverage.generate_mem_toGrothendieck
  change Presieve.ofArrows _ _ ∈ precoverage S sq.X₄
  rw [family_iff, AlgebraicGeometry.Nisnevich.completelyDecomposed_iff_fieldLifting]
  refine ⟨fun K _ a ↦ ?_, ?_⟩
  · rcases AlgebraicGeometry.Nisnevich.distinguished_field_lift
      (sq.map (forget S)).f₂₄ (sq.map (forget S)).f₃₄ K a with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨WalkingPair.left, b, hb⟩
    · exact ⟨WalkingPair.right, b, hb⟩
  · rintro (_ | _) <;> infer_instance

lemma overlap_covering : Sieve.ofTwoArrows (selfDiagonal sq) (overlapMap sq) ∈
    topology S (selfObject sq) := by
  apply Precoverage.generate_mem_toGrothendieck
  change Presieve.ofArrows _ _ ∈ precoverage S (selfObject sq)
  rw [family_iff, AlgebraicGeometry.Nisnevich.completelyDecomposed_iff_fieldLifting]
  refine ⟨fun K _ a ↦ ?_, ?_⟩
  · rcases AlgebraicGeometry.Nisnevich.overlap_field_lift
      (sq.map (forget S)).f₂₄ (sq.map (forget S)).f₃₄ K a with ⟨b, hb⟩ | ⟨b, hb⟩
    · exact ⟨WalkingPair.left, b, hb⟩
    · refine ⟨WalkingPair.right, b ≫ (pullbackSymmetry sq.f₂₄.left
        (pullback.fst sq.f₃₄.left sq.f₃₄.left ≫ sq.f₃₄.left)).hom, ?_⟩
      simpa [overlapMap, fst, selfFst] using hb
  · rintro (_ | _) <;> dsimp [selfDiagonal, overlapMap, fst] <;> infer_instance

/-- Ordinary excision with independently chosen coefficient object and hom universes. -/
lemma sheaf_excision {A : Type uA} [Category.{vA} A]
    (F : (Motivic.SmoothSite S)ᵒᵖ ⥤ A) (hF : Presheaf.IsSheaf (topology S) F) :
    (sq.op.map F).IsPullback := by
  have hm : Mono ((forget S).map sq.f₂₄) := by
    change Mono sq.f₂₄.left
    infer_instance
  have : Mono sq.f₂₄ := (forget S).mono_of_mono_map (f := sq.f₂₄) hm
  exact SquareKit.SheafExcision.excision_of_self_overlap sq (cartesian sq)
    (selfFst sq) (selfSnd sq) (selfDiagonal sq) (overlapMap sq) (overlapToOpen sq)
    (by ext; simp [selfDiagonal, selfFst, fst])
    (by ext; simp [selfDiagonal, selfSnd, snd])
    (square sq.f₃₄ sq.f₃₄).w
    (by simpa [Category.assoc] using (square sq.f₂₄ (selfFst sq ≫ sq.f₃₄)).w.symm)
    hF (square sq.f₃₄ sq.f₃₄) (covering sq) (overlap_covering sq)

lemma types_excision (P : (Motivic.SmoothSite S)ᵒᵖ ⥤ Type w)
    (hP : Presheaf.IsSheaf (topology S) P) : (sq.op.map P).IsPullback := sheaf_excision sq P hP

lemma degreewise_excision (P : (Motivic.SmoothSite S)ᵒᵖ ⥤ SSet.{w})
    (hP : ∀ n : SimplexCategoryᵒᵖ,
      Presheaf.IsSheaf (topology S) (P ⋙ (evaluation _ _).obj n)) (n : SimplexCategoryᵒᵖ) :
    (sq.op.map (P ⋙ (evaluation _ _).obj n)).IsPullback := sheaf_excision sq _ (hP n)

/-- The actual cartesian cube underlying a change of base. -/
def baseChangeProjection {T : Scheme.{u}} (b : T ⟶ S) :
    ((sq.map (Motivic.SmoothSite.baseChange b)).map (forget T)) ⟶ sq.map (forget S) where
  τ₁ := pullback.fst sq.X₁.hom b
  τ₂ := pullback.fst sq.X₂.hom b
  τ₃ := pullback.fst sq.X₃.hom b
  τ₄ := pullback.fst sq.X₄.hom b
  comm₁₂ := (baseChange_square b sq.f₁₂).w
  comm₁₃ := (baseChange_square b sq.f₁₃).w
  comm₂₄ := (baseChange_square b sq.f₂₄).w
  comm₃₄ := (baseChange_square b sq.f₃₄).w

instance baseChange_distinguished {T : Scheme.{u}} (b : T ⟶ S) :
    AlgebraicGeometry.Nisnevich.IsDistinguished
      ((sq.map (Motivic.SmoothSite.baseChange b)).map (forget T)) :=
  AlgebraicGeometry.Nisnevich.IsDistinguished.of_baseChange (sq.map (forget S)) _
    (baseChangeProjection sq b) (baseChange_square b sq.f₁₂)
    (baseChange_square b sq.f₂₄) (baseChange_square b sq.f₃₄)

/-- Identity change of base recovers the entire square, through the existing comparison. -/
def baseChangeId_square : sq.map (Motivic.SmoothSite.baseChange (𝟙 S)) ≅ sq :=
  (Square.mapFunctor.mapIso (Motivic.SmoothSite.baseChangeId S)).app sq

/-- One-stage and two-stage base changes recover the entire square. -/
def baseChangeComp_square {T R : Scheme.{u}} (b : T ⟶ S) (c : R ⟶ T) :
    sq.map (Motivic.SmoothSite.baseChange (c ≫ b)) ≅
      (sq.map (Motivic.SmoothSite.baseChange b)).map (Motivic.SmoothSite.baseChange c) :=
  (Square.mapFunctor.mapIso (Motivic.SmoothSite.baseChangeComp b c)).app sq
end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
