import Applications.Geometry.Nisnevich.Restriction
import Examples.NisnevichSquares

/-! Quadratic gluing after two changes of base and the role of the empty cover. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Motivic
open AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
open Examples.NisnevichSquares Examples.NisnevichQuadratic
namespace Examples.NisnevichRestriction
universe w

/-- Begin with the excision test over ℂ and glue on the rational quadratic square.
Its étale leg has two distinct branches over 4 (see `quadratic_not_mono`). -/
theorem quadratic_matching (P : (SmoothSite (Spec (.of ℂ)))ᵒᵖ ⥤ Type w)
    (he : ∀ X : SmoothSite (Spec (.of ℂ)), IsEmpty X.left → Nonempty (Unique (P.obj (op X))))
    (hp : ∀ sq : Square (SmoothSite (Spec (.of ℂ))),
      Nisnevich.IsDistinguished (sq.map (forget _)) → (sq.op.map P).IsPullback) :
    Presieve.IsSheafFor ((SmoothSite.baseChange realToRational).op ⋙
      (SmoothSite.baseChange complexToReal).op ⋙ P)
      (Sieve.ofTwoArrows siteSquare.f₂₄ siteSquare.f₃₄).arrows := by
  have h := isSheaf_restrict realToRational _
    (isSheaf_restrict complexToReal P ((isSheaf_iff_excision P).mpr ⟨he, hp⟩))
  exact SquareKit.SheafExcision.isSheafFor_of_excision siteSquare _ (types_excision siteSquare _ h)

example : restrictSheaf (Type w) complexToReal ⋙ restrictSheaf (Type w) realToRational ≅
    restrictSheaf (Type w) (complexToReal ≫ realToRational) :=
  restrictSheafComp _ _ _

example : restrictSheaf (Type w) (𝟙 (Spec (.of ℚ))) ≅ 𝟭 _ := restrictSheafId _ _

/-- The target of the right-hand map is computed by evaluation on base changes. -/
example (F : Sheaf (topology (Spec (.of ℚ))) (Type 1))
    (G : Sheaf (topology (Spec (.of ℂ))) (Type 1)) :
    ((presheafToSheaf (topology (Spec (.of ℂ))) (Type 1)).obj
      ((SmoothSite.baseChange (complexToReal ≫ realToRational)).op.lan.obj F.obj) ⟶ G) ≃
    (F ⟶ (restrictSheaf (Type 1) (complexToReal ≫ realToRational)).obj G) :=
  (restrictAdjunction (complexToReal ≫ realToRational)).homEquiv F G

example (P : (SmoothSite (Spec (.of ℂ)))ᵒᵖ ⥤ SSet.{w})
    (h : ∀ n : SimplexCategoryᵒᵖ, Presheaf.IsSheaf (topology _) (P ⋙ (evaluation _ _).obj n))
    (n : SimplexCategoryᵒᵖ) :
    Presheaf.IsSheaf (topology (Spec (.of ℚ))) (((SmoothSite.baseChange
      (complexToReal ≫ realToRational)).op ⋙ P) ⋙ (evaluation _ _).obj n) :=
  degreewise_restrict _ P h n

/-- Every square passes the pullback test, yet the two constant sections disagree
even on the empty scheme. -/
theorem constant_bool :
    let P := (Functor.const (SmoothSite (Spec (.of ℂ)))ᵒᵖ).obj Bool
    (∀ sq : Square (SmoothSite (Spec (.of ℂ))), (sq.op.map P).IsPullback) ∧
      ¬ Presheaf.IsSheaf (topology (Spec (.of ℂ))) P := by
  intro P
  constructor
  · intro sq
    change IsPullback (𝟙 Bool) (𝟙 Bool) (𝟙 Bool) (𝟙 Bool)
    exact IsPullback.of_horiz_isIso ⟨rfl⟩
  · intro h
    let X := SmoothSite.mk (𝟙 (Spec (.of ℂ)))
    let E := openObj X ⊥ isCompact_empty
    have he : IsEmpty E.left := ⟨fun x ↦ x.property⟩
    obtain ⟨hu⟩ := ((isSheaf_iff_excision P).mp h).1 E he
    exact Bool.false_ne_true (hu.uniq false |>.trans (hu.uniq true).symm)

/-- Instead of one Boolean per scheme, allow an independent value at each
absolute complex point. Restriction just evaluates on the composite point. -/
def colors : (SmoothSite (Spec (.of ℂ)))ᵒᵖ ⥤ Type where
  obj X := (Spec (.of ℂ) ⟶ X.unop.left) → Bool
  map f := ↾fun g x ↦ g (x ≫ f.unop.left)
  map_id := by intro X; ext g x; simp
  map_comp := by intro X Y Z f g; ext h x; simp

open AlgebraicGeometry.Nisnevich Scheme.ReducedClosed

private lemma colors_excision (sq : Square (SmoothSite (Spec (.of ℂ))))
    (h : IsDistinguished (sq.map (forget _))) :
    (sq.op.map colors).IsPullback := by
  classical
  let i := sq.f₂₄.left
  let p := sq.f₃₄.left
  have : IsOpenImmersion i := h.openImmersion
  have : IsIso (pullback.fst (ι i.opensRange.compl) p) := h.complementIso
  refine (Types.isPullback_iff _ _ _ _).mpr ⟨(sq.op.map colors).fac, ?_, ?_⟩
  · rintro a b ⟨hu, hv⟩
    funext x
    rcases distinguished_field_lift i p ℂ x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact congrFun hu y
    · exact congrFun hv y
  · intro a b hab
    have cross (y : Spec (.of ℂ) ⟶ sq.X₂.left) (z : Spec (.of ℂ) ⟶ sq.X₃.left)
        (e : y ≫ i = z ≫ p) : a y = b z := by
      obtain ⟨l, rfl, rfl⟩ := PullbackCone.IsLimit.lift' h.cartesian.isLimit y z e
      exact congrFun hab l
    have glue (x : Spec (.of ℂ) ⟶ sq.X₄.left) :
        ∃ v : Bool, (∀ y, y ≫ i = x → v = a y) ∧ (∀ z, z ≫ p = x → v = b z) := by
      by_cases hx : ∃ y, y ≫ i = x
      · obtain ⟨y, rfl⟩ := hx
        exact ⟨a y, fun y' e ↦ congrArg a ((cancel_mono i).mp e.symm),
          fun z e ↦ cross y z e.symm⟩
      obtain ⟨z, hz⟩ := (distinguished_field_lift i p ℂ x).resolve_left hx
      refine ⟨b z, fun y e ↦ (hx ⟨y, e⟩).elim, fun z' hz' ↦ ?_⟩
      have hr : Set.range x ⊆ i.opensRange.compl := by
        rintro _ ⟨t, rfl⟩ ht
        have hs : Set.range x ⊆ Set.range i := by
          rintro _ ⟨s, rfl⟩
          rw [Subsingleton.elim s t]
          exact ht
        exact hx ⟨IsOpenImmersion.lift i x hs, IsOpenImmersion.lift_fac i x hs⟩
      have hc := lift_ι i.opensRange.compl x hr
      exact congrArg b (unique_lift_over_closed p _ _ z z' (hc.trans hz.symm) (hc.trans hz'.symm))
    choose t ht ht' using glue
    exact ⟨t, funext fun y ↦ ht _ y rfl, funext fun z ↦ ht' _ z rfl⟩

/-- Every matching family of colors on the non-monic quadratic cover glues uniquely. -/
theorem quadratic_colors : Presieve.IsSheafFor
    ((SmoothSite.baseChange realToRational).op ⋙ (SmoothSite.baseChange complexToReal).op ⋙ colors)
    (Sieve.ofTwoArrows siteSquare.f₂₄ siteSquare.f₃₄).arrows := by
  apply quadratic_matching colors _ colors_excision
  intro X h
  have : IsEmpty (Spec (.of ℂ) ⟶ X.left) := ⟨fun x ↦ h.false (x (⊥ : PrimeSpectrum ℂ))⟩
  exact ⟨inferInstanceAs (Unique ((Spec (.of ℂ) ⟶ X.left) → Bool))⟩
end Examples.NisnevichRestriction
