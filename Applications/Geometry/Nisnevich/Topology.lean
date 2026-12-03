import Applications.Geometry.Nisnevich.CompletelyDecomposed
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.Sites.JointlySurjective
/-! The Nisnevich precoverage, coverage and generated topology on all schemes.
Residue splitting is the public contract; all-field tests derive the coverage laws. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
namespace AlgebraicGeometry.Nisnevich
universe u w
abbrev fieldTest (K : Type u) [Field K] : Precoverage Scheme.{u} :=
  Types.jointlySurjectivePrecoverage.comap (coyoneda.obj (op (Spec (.of K))))
def fieldTests : Precoverage Scheme.{u} where
  coverings X := {R | ∀ (K : Type u) [Field K], R ∈ fieldTest K X}
instance : fieldTests.{u}.HasIsos where
  mem_coverings_of_isIso f _ _K _ := Precoverage.mem_coverings_of_isIso f
instance : fieldTests.{u}.IsStableUnderComposition where
  comp_mem_coverings {_ι} _S _X f hf _σ _Y g hg K _ :=
    Precoverage.comp_mem_coverings f (hf K) g (fun i ↦ hg i K)
instance : fieldTests.{u}.IsStableUnderBaseChange where
  mem_coverings_of_isPullback {_ι} _S _X f hf _Y g _P p₁ p₂ hp K _ :=
    Precoverage.mem_coverings_of_isPullback f (hf K) g p₁ p₂ hp
instance : fieldTests.{u}.IsStableUnderSup where
  sup_mem_coverings {_X} _R _S hR _ K _ := by
    rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff]
    intro x
    obtain ⟨Y, g, hg, hx⟩ := (Presieve.mem_comap_jointlySurjectivePrecoverage_iff _).mp (hR K) x
    exact ⟨Y, g, Or.inl hg, hx⟩
def precoverage : Precoverage Scheme.{u} :=
  fieldTests ⊓ CategoryTheory.MorphismProperty.precoverage @Etale
instance : precoverage.{u}.HasIsos := inferInstanceAs (fieldTests ⊓ _).HasIsos
instance : precoverage.{u}.IsStableUnderComposition := inferInstanceAs (fieldTests ⊓ _).IsStableUnderComposition
instance : precoverage.{u}.IsStableUnderBaseChange := inferInstanceAs (fieldTests ⊓ _).IsStableUnderBaseChange
instance : precoverage.{u}.IsStableUnderSup where
  sup_mem_coverings {_X} _R _S hR hS :=
    ⟨Precoverage.sup_mem_coverings hR.1 hS.1, fun _ _ h ↦ h.elim (fun h ↦ hR.2 h) (fun h ↦ hS.2 h)⟩
abbrev coverage : Coverage Scheme.{u} := precoverage.toCoverage
abbrev topology : GrothendieckTopology Scheme.{u} := precoverage.toGrothendieck
lemma field_family {X : Scheme.{u}} {ι : Type w} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) :
    Presieve.ofArrows U f ∈ fieldTests X ↔
      ∀ (K : Type u) [Field K], ∀ (a : Spec (.of K) ⟶ X),
        ∃ i, ∃ (b : Spec (.of K) ⟶ U i), b ≫ f i = a := by
  change (∀ (K : Type u) [Field K], Presieve.ofArrows U f ∈ fieldTest K X) ↔ _
  simp only [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff, Set.mem_range]
  rfl
lemma family_iff {X : Scheme.{u}} {ι : Type w} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) :
    Presieve.ofArrows U f ∈ precoverage X ↔ CompletelyDecomposed U f ∧ ∀ i, Etale (f i) := by
  change (Presieve.ofArrows U f ∈ fieldTests X ∧
    Presieve.ofArrows U f ∈ CategoryTheory.MorphismProperty.precoverage @Etale X) ↔ _
  rw [field_family, CategoryTheory.MorphismProperty.ofArrows_mem_precoverage]
  exact and_congr (completelyDecomposed_iff_fieldLifting U f).symm Iff.rfl

instance : Precoverage.Small.{u} precoverage.{u} where
  zeroHypercoverSmall {X} E := by
    have h := (family_iff E.X E.f).mp E.mem₀
    obtain ⟨pick, hp⟩ := exists_small_refinement h.1
    exact ⟨X, pick, (family_iff _ _).mpr ⟨hp, fun x ↦ h.2 (pick x)⟩⟩

lemma precoverage_le_etale : precoverage.{u} ≤ Scheme.etalePrecoverage := by
  intro X R h
  obtain ⟨ι, U, f, rfl⟩ := R.exists_eq_ofArrows
  have hf := (family_iff U f).mp h
  rw [Scheme.etalePrecoverage, Scheme.ofArrows_mem_precoverage_iff]
  refine ⟨?_, hf.2⟩
  intro x
  obtain ⟨i, y, hy, _⟩ := hf.1 x
  exact ⟨i, y, hy⟩
lemma zariski_precoverage_le : Scheme.precoverage @IsOpenImmersion ≤ precoverage.{u} := by
  intro X R h
  obtain ⟨ι, U, f, rfl⟩ := R.exists_eq_ofArrows
  have hf := (Scheme.ofArrows_mem_precoverage_iff _).mp h
  apply (family_iff U f).mpr
  let (i : ι) : IsOpenImmersion (f i) := hf.2 i
  refine ⟨?_, fun i ↦ inferInstance⟩
  intro x
  obtain ⟨i, y, hy⟩ := hf.1 x
  exact ⟨i, y, hy, inferInstance⟩
lemma topology_le_etale : topology.{u} ≤ Scheme.etaleTopology :=
  Precoverage.toGrothendieck_mono precoverage_le_etale
lemma zariski_le_topology : Scheme.zariskiTopology ≤ topology.{u} :=
  Precoverage.toGrothendieck_mono zariski_precoverage_le
/-- An arbitrary indexed family belongs to the Nisnevich precoverage. -/
abbrev IsCover {X : Scheme.{u}} {ι : Type w} (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) : Prop :=
  Presieve.ofArrows U f ∈ precoverage X

lemma empty_cover_iff {X : Scheme.{u}} {ι : Type w} [IsEmpty ι]
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) : IsCover U f ↔ IsEmpty X := by
  rw [IsCover, family_iff, empty_iff]
  simp

lemma identity_cover (X : Scheme.{u}) : Presieve.singleton (𝟙 X) ∈ precoverage X :=
  Precoverage.mem_coverings_of_isIso _

lemma pullback_cover {X Y : Scheme.{u}} {ι : Type w} {U : ι → Scheme.{u}}
    {f : ∀ i, U i ⟶ X} (h : IsCover U f) (g : Y ⟶ X) :
    IsCover (fun i ↦ pullback g (f i)) (fun i ↦ pullback.fst g (f i)) :=
  Precoverage.mem_coverings_of_isPullback f h g _ _ (fun i ↦ IsPullback.of_hasPullback g (f i))

lemma covering_sieve {X : Scheme.{u}} {ι : Type w} {U : ι → Scheme.{u}}
    {f : ∀ i, U i ⟶ X} (h : IsCover U f) : Sieve.ofArrows U f ∈ topology X :=
  Precoverage.generate_mem_toGrothendieck h

/-- Field-valued lifting and étaleness are a direct membership test. -/
lemma cover_iff_fieldLifting {X : Scheme.{u}} {ι : Type w}
    (U : ι → Scheme.{u}) (f : ∀ i, U i ⟶ X) :
    IsCover U f ↔ FieldLifting U f ∧ ∀ i, Etale (f i) := by
  rw [IsCover, family_iff, completelyDecomposed_iff_fieldLifting]

/-- A small covering refinement retains the original arrows, with identity refinement maps. -/
lemma exists_small_cover_refinement {X : Scheme.{u}} {ι : Type w}
    {U : ι → Scheme.{u}} {f : ∀ i, U i ⟶ X} (h : IsCover U f) :
    ∃ pick : X → ι, IsCover (fun x ↦ U (pick x)) (fun x ↦ f (pick x)) ∧
      ∀ x, 𝟙 (U (pick x)) ≫ f (pick x) = f (pick x) := by
  have hf := (family_iff U f).mp h
  obtain ⟨pick, hp⟩ := exists_small_refinement hf.1
  exact ⟨pick, (family_iff _ _).mpr ⟨hp, fun x ↦ hf.2 (pick x)⟩,
    fun x ↦ refinement_eq f pick x⟩
end AlgebraicGeometry.Nisnevich
