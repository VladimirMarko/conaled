import SquareKit.SmoothFiniteObject
import SquareKit.SmoothClutchingTorsor

/-! Finite-subobject semantic controls: arbitrary propositions, empty stages,
arbitrary parameters and disconnected equality decisions. -/
noncomputable section
namespace Examples.SmoothFiniteSubobject
open CategoryTheory Opposite SquareKit SquareKit.SheafPredicate
open SquareKit.SheafDecidableEquality SquareKit.SmoothOpenSite

theorem proposition_inhabitants (Γ : Sheaf topology Type)
    (P : Subfunctor Γ.obj) (hP : Closed P) :
    DecidableOver (inclusion P hP) ∧ SheafImage.localImage ⊤ (inclusion P hP) = P :=
  ⟨proposition_over P hP, subtype_image P hP⟩

theorem empty_subtype (Γ : Sheaf topology Type) :
    DecidableOver (inclusion (bottom Γ) bottom_closed) ∧
      SheafImage.localImage ⊤ (inclusion (bottom Γ) bottom_closed) = bottom Γ :=
  proposition_inhabitants Γ _ bottom_closed

theorem arbitrary_parameter_subtype (Γ : Sheaf topology Type) (n : Nat)
    (P : Subfunctor (finiteFamily n Γ).obj) (hP : Closed P) :
    DecidableOver (inclusion P hP ≫ finiteFamilyProjection n Γ) :=
  finiteSubfamily_decidableOver n Γ P hP

theorem arbitrary_parameter_substitution {Γ Δ T : Sheaf topology Type} (n : Nat)
    (P : Subfunctor (finiteFamily n Γ).obj) (hP : Closed P)
    (f : T ⟶ subtype P hP) (q : T ⟶ Δ) (σ : Δ ⟶ Γ)
    (sq : IsPullback f q (inclusion P hP ≫ finiteFamilyProjection n Γ) σ) :
    DecidableOver q :=
  over_pullback sq (arbitrary_parameter_subtype Γ n P hP)

theorem parameter_projection_substitution (n : Nat)
    (P : Subfunctor (finiteFamily n (finiteOrdinal 2)).obj) (hP : Closed P) :
    DecidableOver (Limits.pullback.snd
      (inclusion P hP ≫ finiteFamilyProjection n (finiteOrdinal 2))
      (SheafRelation.fst (finiteOrdinal 2) (finiteOrdinal 2))) :=
  over_pullback (IsPullback.of_hasPullback _ _)
    (arbitrary_parameter_subtype _ n P hP)

/-- The parameter substitution just tested really forgets a coordinate. -/
theorem parameter_projection_not_injective :
    ¬ Function.Injective ((SheafRelation.fst (finiteOrdinal 2) (finiteOrdinal 2)).hom.app
      (op (op (SmoothPresentationSite.free 0)))) := by
  intro h
  let z := (finiteLabel 2).app (op (op (SmoothPresentationSite.free 0))) (0 : Fin 2)
  let o := (finiteLabel 2).app (op (op (SmoothPresentationSite.free 0))) (1 : Fin 2)
  have he : (z, z) = (z, o) := h rfl
  have hl := finiteLabel_real_injective 2 (congrArg Prod.snd he)
  change (0 : Fin 2) = 1 at hl
  norm_num at hl

theorem group_labels_decidable (G : Type) [Group G] [DecidableEq G] :
    DecidableEquality (locallyConstantGroupSheaf G) := by
  let labels : (Functor.const SmoothPresentationSite.Siteᵒᵖ).obj G ⟶
      (locallyConstantGroupSheaf G).obj :=
    Functor.whiskerRight (constantLabel G) (forget GrpCat.{0})
  let : Presheaf.IsLocallySurjective topology labels :=
    ⟨fun s => Presheaf.imageSieve_mem topology (constantLabel G) s⟩
  let : Presheaf.IsLocallyInjective topology labels :=
    ⟨fun x y h => Presheaf.equalizerSieve_mem topology (constantLabel G) x y h⟩
  exact of_constant_labels labels

open SquareKit.SmoothClutching SquareKit.SmoothPresentationSite

theorem disconnected_decision (G : Type) [Group G] [DecidableEq G] (c : G) :
    join (equalizer (transition G c) (constantSection puncturedSheaf 1))
      (different (transition G c) (constantSection puncturedSheaf 1)) = ⊤ :=
  equalizer_or_different _ _ (group_labels_decidable G)

/-- A global inequality of maps does not give internal inequality everywhere:
the transition equals the identity label on the negative component. -/
theorem disconnected_not_everywhere_different (G : Type) [Group G] (c : G) :
    different (transition G c) (constantSection puncturedSheaf 1) ≠ ⊤ := by
  intro h
  let x := puncturedPoint (-1) (by norm_num)
  have he : (transition G c).hom.app (op (op (free 0))) (ordinaryPoint punctured x) =
      (constantSection puncturedSheaf (1 : G)).hom.app (op (op (free 0)))
        (ordinaryPoint punctured x) := by
    apply (constantLabelRealEquiv G).symm.injective
    change labelAt G (transition G c) x = labelAt G (constantSection puncturedSheaf 1) x
    rw [labelAt_constant, transition_label G c false x (by norm_num [x, puncturedPoint, signOpen])]
    rfl
  have hn : (different (transition G c) (constantSection puncturedSheaf 1)).obj
      (op (op (free 0))) (ordinaryPoint punctured x) := by rw [h]; trivial
  have hb := (unequal_means_empty _ _).mp hn (𝟙 _) (by simpa using he)
  obtain ⟨V, f, hf, _⟩ := realPoint_lift ⊥ hb (𝟙 _)
  exact hf

end Examples.SmoothFiniteSubobject
