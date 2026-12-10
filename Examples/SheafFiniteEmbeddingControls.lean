import Examples.SheafFiniteEmbedding

/-! Original embedding witnesses applied to finite normalization and base change. -/
noncomputable section
open CategoryTheory SquareKit Examples
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Examples.SheafFiniteEmbedding.Controls
open SheafFiniteEmbedding
variable {Γ Δ : SheafFiniteFiber.Context}

/-- The native original-contract constructor feeds the public normalizer. -/
theorem normalizer_from_injection (A : SplitSheaf.Ty Γ)
    (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
    (e : SplitSheaf.Tm (SplitSheaf.tySub (SmoothOpenSite.finiteType n) (SplitSheaf.p A)))
    (d : SplitSheaf.Tm (SheafFiniteFiber.injectivityBody A (SmoothOpenSite.finiteType n) e)) :
    SheafFiniteEmbedding.normalizationIso A n e (Comparison.embeddingOfInjection A _ e d) =
      SheafFiniteNormalization.normalizationIso A n e d := by
  unfold SheafFiniteEmbedding.normalizationIso
  rw [Comparison.injection_embedding]

namespace Identity
variable (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
abbrev family := SmoothOpenSite.finiteType n
def embedding : SplitSheaf.Tm (embeddingFamily (family n) (family n) (SplitSheaf.q (family n))) :=
  Comparison.embeddingOfInjection _ _ _
    (SheafFiniteFiber.injectivitySection _ _ _ (fun _ _ _ _ h => h))
def normalized := SheafFiniteEmbedding.normalizationIso (family n) n (SplitSheaf.q (family n)) (embedding n)
theorem both_roundtrips : (normalized n).hom ≫ (normalized n).inv = 𝟙 _ ∧
    (normalized n).inv ≫ (normalized n).hom = 𝟙 _ :=
  ⟨(normalized n).hom_inv_id, (normalized n).inv_hom_id⟩
theorem retains_index : (normalized n).hom ≫ SheafFiniteNormalization.indexMap (family n) n (SplitSheaf.q (family n)) = 𝟙 _ := by
  exact Normalization.forward_index _ _ _ _
theorem over_base : (normalized n).hom ≫ SplitSheaf.p (SheafFiniteNormalization.domain (family n) n (SplitSheaf.q (family n))) =
    SplitSheaf.p (family n) := Normalization.forward_over _ _ _ _
theorem preserves_cover {X : SheafFiniteFiber.Context} (q : SplitSheaf.extension (family n) ⟶ X) :
    SheafImage.localImage ⊤ ((normalized n).inv ≫ q) = SheafImage.localImage ⊤ q :=
  Normalization.cover_localImage _ _ _ _ q
theorem recovers_cover {X : SheafFiniteFiber.Context} (q : SplitSheaf.extension (family n) ⟶ X) :
    (normalized n).hom ≫ (normalized n).inv ≫ q = q := Normalization.cover_recovery _ _ _ _ q
end Identity

namespace Subfamily
variable (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
    (P : Subfunctor (SplitSheaf.extension (SmoothOpenSite.finiteType n)).obj)
    (hP : SheafPredicate.Closed P)
abbrev family := SheafFiniteFiber.subfamily (SmoothOpenSite.finiteType n) P hP
abbrev inclusion := SheafFiniteFiber.inclusion (SmoothOpenSite.finiteType n) P hP
def embedding : SplitSheaf.Tm (embeddingFamily (family n P hP) (SmoothOpenSite.finiteType n) (inclusion n P hP)) :=
  Comparison.embeddingOfInjection _ _ _ (SheafFiniteFiber.injectivitySection _ _ _
    (SheafFiniteFiber.inclusion_injective _ P hP))
def normalized := SheafFiniteEmbedding.normalizationIso (family n P hP) n (inclusion n P hP) (embedding n P hP)
theorem agrees : normalized n P hP = SheafFiniteNormalization.subfamilyIso n P hP :=
  normalizer_from_injection _ _ _ _
theorem both_roundtrips : (normalized n P hP).hom ≫ (normalized n P hP).inv = 𝟙 _ ∧
    (normalized n P hP).inv ≫ (normalized n P hP).hom = 𝟙 _ :=
  ⟨(normalized n P hP).hom_inv_id, (normalized n P hP).inv_hom_id⟩
theorem retains_index : (normalized n P hP).hom ≫ SheafFiniteNormalization.indexMap (family n P hP) n (inclusion n P hP) =
    SplitSheaf.pair (SmoothOpenSite.finiteType n) (SplitSheaf.p (family n P hP)) (inclusion n P hP) :=
  Normalization.forward_index _ _ _ _
theorem over_base :
    (normalized n P hP).hom ≫ SplitSheaf.p (SheafFiniteNormalization.domain (family n P hP) n (inclusion n P hP)) =
      SplitSheaf.p (family n P hP) ∧
    (normalized n P hP).inv ≫ SplitSheaf.p (family n P hP) =
      SplitSheaf.p (SheafFiniteNormalization.domain (family n P hP) n (inclusion n P hP)) :=
  ⟨Normalization.forward_over _ _ _ _, Normalization.reverse_over _ _ _ _⟩
theorem preserves_cover {X : SheafFiniteFiber.Context} (q : SplitSheaf.extension (family n P hP) ⟶ X) :
    SheafImage.localImage ⊤ ((normalized n P hP).inv ≫ q) = SheafImage.localImage ⊤ q :=
  Normalization.cover_localImage _ _ _ _ q
theorem recovers_cover {X : SheafFiniteFiber.Context} (q : SplitSheaf.extension (family n P hP) ⟶ X) :
    (normalized n P hP).hom ≫ (normalized n P hP).inv ≫ q = q := Normalization.cover_recovery _ _ _ _ q
end Subfamily

namespace Singleton
variable (P : Subfunctor Γ.obj) (hP : SheafPredicate.Closed P)
abbrev bound := SmoothOpenSite.numeral (Γ := Γ) 1
abbrev predicate := SheafFiniteFiber.singletonPredicate P
abbrev closed := SheafFiniteFiber.singletonPredicate_closed P hP
def embedding := Subfamily.embedding bound (predicate P) (closed P hP)
def normalized := SheafFiniteEmbedding.normalizationIso (Subfamily.family bound (predicate P) (closed P hP))
  bound (Subfamily.inclusion bound (predicate P) (closed P hP)) (embedding P hP)
theorem agrees : normalized P hP = SheafFiniteNormalization.singletonIso P hP :=
  Subfamily.agrees _ _ _
/-- No decision procedure or inhabitant of the arbitrary proposition is required. -/
theorem membership (x : Γ.obj.Elements) :
    Nonempty ((SheafFiniteNormalization.domain (Subfamily.family bound (predicate P) (closed P hP))
      bound (Subfamily.inclusion bound (predicate P) (closed P hP))).family.obj x) ↔ P.obj x.obj x.val :=
  SheafFiniteNormalization.singleton_domain_inhabited P hP x
theorem both_roundtrips : (normalized P hP).hom ≫ (normalized P hP).inv = 𝟙 _ ∧
    (normalized P hP).inv ≫ (normalized P hP).hom = 𝟙 _ :=
  ⟨(normalized P hP).hom_inv_id, (normalized P hP).inv_hom_id⟩
end Singleton

namespace Empty
variable (n : SplitSheaf.Tm (SmoothOpenSite.naturalType Γ))
abbrev predicate := SheafPredicate.bottom (SplitSheaf.extension (SmoothOpenSite.finiteType n))
abbrev family := Subfamily.family n (predicate n) SheafPredicate.bottom_closed
abbrev inclusion := Subfamily.inclusion n (predicate n) SheafPredicate.bottom_closed
def embedding := Subfamily.embedding n (predicate n) SheafPredicate.bottom_closed
def normalized := SheafFiniteEmbedding.normalizationIso (family n) n (inclusion n) (embedding n)
theorem agrees : normalized n = SheafFiniteNormalization.emptyIso n := Subfamily.agrees _ _ _
theorem both_roundtrips : (normalized n).hom ≫ (normalized n).inv = 𝟙 _ ∧
    (normalized n).inv ≫ (normalized n).hom = 𝟙 _ :=
  ⟨(normalized n).hom_inv_id, (normalized n).inv_hom_id⟩
theorem only_empty_covered (x : Γ.obj.Elements)
    (h : Nonempty ((SheafFiniteNormalization.domain (family n) n (inclusion n)).family.obj x)) :
    (⊥ : Sieve x.obj.unop) ∈ SmoothOpenSite.topology x.obj.unop :=
  SheafFiniteNormalization.empty_domain_section n x h
/-- At bound one, emptiness of membership is exactly empty-cover locality. -/
theorem singleton_stages (x : Γ.obj.Elements) :
    Nonempty ((SheafFiniteNormalization.domain (family (SmoothOpenSite.numeral (Γ := Γ) 1))
      (SmoothOpenSite.numeral (Γ := Γ) 1) (inclusion (SmoothOpenSite.numeral (Γ := Γ) 1))).family.obj x) ↔
      (⊥ : Sieve x.obj.unop) ∈ SmoothOpenSite.topology x.obj.unop :=
  SheafFiniteNormalization.empty_singleton_domain_inhabited x
end Empty

namespace ChangingLabels
open SheafFiniteNormalization.ChangingLabels
def embedding := Comparison.embeddingOfInjection finite finite (SplitSheaf.q finite) injectivity
def normalized := SheafFiniteEmbedding.normalizationIso finite bound (SplitSheaf.q finite) embedding
def sectionMap := originalSection ≫ normalized.hom

theorem section_agrees : sectionMap = normalizedSection := by
  unfold sectionMap normalized embedding
  rw [normalizer_from_injection]
  rfl

theorem recovers_varying_label : sectionMap ≫ SheafFiniteNormalization.indexMap finite bound (SplitSheaf.q finite) ≫
    (SmoothOpenSite.finiteNumeralIso 2 parameter).hom ≫ SheafRelation.fst _ _ = 𝟙 parameter := by
  rw [section_agrees]
  exact label_recovered

theorem real_labels_distinct :
    (sectionMap ≫ SheafFiniteNormalization.indexMap finite bound (SplitSheaf.q finite) ≫
      (SmoothOpenSite.finiteNumeralIso 2 parameter).hom ≫ SheafRelation.fst _ _).hom.app
        (Opposite.op (Opposite.op (SmoothPresentationSite.free 0)))
        ((SmoothOpenSite.finiteLabel 2).app _ (0 : Fin 2)) ≠
    (sectionMap ≫ SheafFiniteNormalization.indexMap finite bound (SplitSheaf.q finite) ≫
      (SmoothOpenSite.finiteNumeralIso 2 parameter).hom ≫ SheafRelation.fst _ _).hom.app
        (Opposite.op (Opposite.op (SmoothPresentationSite.free 0)))
        ((SmoothOpenSite.finiteLabel 2).app _ (1 : Fin 2)) := by
  rw [section_agrees]
  exact labels_differ
end ChangingLabels

namespace NoninjectiveParameter
open SheafFiniteNormalization.NoninjectiveBaseChange
def embedding := Comparison.embeddingOfInjection original original (SplitSheaf.q original) originalWitness
def pulledEmbedding := Normalization.pulledWitness original bound (SplitSheaf.q original) embedding controlMap
def originalIso := SheafFiniteEmbedding.normalizationIso original bound (SplitSheaf.q original) embedding
def pulledIso := SheafFiniteEmbedding.normalizationIso pulled (SplitSheaf.tmSub bound controlMap)
  (SplitSheaf.tmSub (SplitSheaf.q original) (SplitSheaf.lift original controlMap)) pulledEmbedding

theorem parameter_noninjective :
    ¬ Function.Injective (controlMap.hom.app (Opposite.op (Opposite.op (SmoothPresentationSite.free 0)))) :=
  controlMap_noninjective

theorem maps_commute :
    pulledIso.hom ≫ SheafFiniteNormalization.domainMap original bound (SplitSheaf.q original) controlMap =
      SplitSheaf.lift original controlMap ≫ originalIso.hom ∧
    pulledIso.inv ≫ SplitSheaf.lift original controlMap =
      SheafFiniteNormalization.domainMap original bound (SplitSheaf.q original) controlMap ≫ originalIso.inv :=
  ⟨Normalization.forward_sub _ _ _ _ _, Normalization.reverse_sub _ _ _ _ _⟩
end NoninjectiveParameter

end Examples.SheafFiniteEmbedding.Controls
