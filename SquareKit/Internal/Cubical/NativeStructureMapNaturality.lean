import SquareKit.Internal.Cubical.StructureMapNaturality.Original

/-! Selected structure-map naturality for an endomorphism of one admitted code.
The two pointed objects may differ. The supplied equivalence record and
preservation path are data, with no extra coherence premises for callers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.StructureMapNaturality
open CategoryTheory SmallUniverse StructureIdentity.Native
universe u
variable {Γ Δ : Context.{u+1}} (a : Γ ⟶ smallFamilyCodes.{u})
  (f : liftedDecode a ⟶ liftedDecode a) (E : HomotopyEquivalence f)
  (s t : Term (liftedDecode a))
  (P : Term (homogeneousPath (liftedDecode a) (Term.map f s) t))

/-- The supplied complete equivalence and preservation input. -/
noncomputable abbrev structured : Term (equivalences .carrier s t) :=
  RecoverySuppliedWhole.structured a f E s t P

/-- Observation recovers the entire equivalence record, including contractions. -/
theorem structured_record : (EquivalenceFamilies.equivSections _ _).symm
    (sigmaFst (structured a f E s t P)) = ⟨f,E⟩ := by
  simp only [structured, RecoverySuppliedWhole.structured, sigmaFst_intro]
  exact Equiv.symm_apply_apply _ _

/-- The actual selected structure-identity map, retaining the supplied witness. -/
noncomputable abbrev path :
    Term (homogeneousPath (objects .carrier Γ)
      (objectOf .carrier a s) (objectOf .carrier a t)) :=
  Examples.RestrictedGroupNerveComparison.Pointed.GenericField.structuredPath a a s t f E P

/-- The public path is the selected forward map on the supplied full input. -/
theorem path_selected : path a f E s t P =
    Term.map (StructuredIdentity.UaComparison.explicitMap .carrier a s a t)
      (structured a f E s t P) := rfl

/-- Substitution of a whole native path, including its interior. -/
noncomputable abbrev reindexPath (σ : Δ ⟶ Γ)
    (p : Term (homogeneousPath (objects .carrier Γ)
      (objectOf .carrier a s) (objectOf .carrier a t))) :
    Term (homogeneousPath (objects .carrier Δ)
      (objectOf .carrier (σ ≫ a) (Term.reindex s σ))
      (objectOf .carrier (σ ≫ a) (Term.reindex t σ))) :=
  Examples.RestrictedGroupNerveComparison.PointedCarrierSubstitution.reindexPath a a s t σ p

/-- Reindex the selected map output, or reindex all supplied input data first. -/
noncomputable abbrev Naturality (σ : Δ ⟶ Γ) : Type _ := Term (homogeneousPath
      (homogeneousPath (objects .carrier Δ)
        (objectOf .carrier (σ ≫ a) (Term.reindex s σ))
        (objectOf .carrier (σ ≫ a) (Term.reindex t σ)))
      (reindexPath a s t σ (path a f E s t P))
      (path (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
        (Term.reindex s σ) (Term.reindex t σ) (homogeneousReindex P σ)))

/-- The selected native higher cell, derived without extra caller coherence. -/
noncomputable def naturality (σ : Δ ⟶ Γ) : Naturality a f E s t P σ :=
  RecoverySuppliedWhole.genericNaturalityComplete a σ f E s t P

/-- Retag by body observations without extra internal coherence premises. -/
noncomputable def naturalityOfBodies (σ : Δ ⟶ Γ)
    {x y : Term (objects .carrier Δ)}
    (p q : Term (homogeneousPath (objects .carrier Δ) x y))
    (hp : pathApp p = pathApp (reindexPath a s t σ (path a f E s t P)))
    (hq : pathApp q = pathApp
      (path (σ ≫ a) (Functor.whiskerLeft σ.mapElements f) (E.reindex σ)
        (Term.reindex s σ) (Term.reindex t σ) (homogeneousReindex P σ))) :
    Term (homogeneousPath _ p q) :=
  RecoveryHigherBodies.comparison p q _ _ (naturality a f E s t P σ) hp hq
end SquareKit.Cubical.Presheaf.StructureMapNaturality
