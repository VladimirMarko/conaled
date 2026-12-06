import Examples.RestrictedGroupNerveNaturality.Original.EquivalencePaths
import Examples.RestrictedGroupNerveNaturality.Original.IdentityPrefix

section GenericReindexComparison
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.GenericEquivalencePathReindex
open CategoryTheory EquivalenceFamilies SeedActualPrefix
universe u

theorem mapLine_congr {Ξ : Context.{u}} {A B : Family Ξ}
    {f f' g g' : A ⟶ B} (hf : f = f') (hg : g = g')
    (H : Term (homogeneousPath (reindex B (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
    (H' : Term (homogeneousPath (reindex B (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f') (generic A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g') (generic A))))
    (hH : HEq H H') : EquivalencePaths.mapLine f g H = EquivalencePaths.mapLine f' g' H' := by
  cases hf
  cases hg
  cases eq_of_heq hH
  rfl

variable {Γ Δ : Context.{u+1}} {C D : Family Γ} (σ : Δ ⟶ Γ)
  (e d : Σ f : C ⟶ D, HomotopyEquivalence f)
  (H : Term (homogeneousPath (reindex D (projection C))
    (Term.map (Functor.whiskerLeft (projection C).mapElements e.1) (generic C))
    (Term.map (Functor.whiskerLeft (projection C).mapElements d.1) (generic C))))
  (F : Filling C) (hF : F.Lawful) (G : Filling D) (hG : G.Lawful)
  (e' d' : Σ f : reindex C σ ⟶ reindex D σ, HomotopyEquivalence f)
  (he : RecoveryEquivalenceWitness.reindexRecord e σ = e')
  (hd : RecoveryEquivalenceWitness.reindexRecord d σ = d')
  (H' : Term (homogeneousPath (reindex (reindex D σ) (projection (reindex C σ)))
    (Term.map (Functor.whiskerLeft (projection (reindex C σ)).mapElements e'.1) (generic (reindex C σ)))
    (Term.map (Functor.whiskerLeft (projection (reindex C σ)).mapElements d'.1) (generic (reindex C σ)))))
  (hH : HEq (homogeneousReindex H (liftSub C σ)) H')
  (F' : Filling (reindex C σ)) (hF' : F'.Lawful)
  (G' : Filling (reindex D σ)) (hG' : G'.Lawful)

noncomputable def restricted :
    Term (homogeneousPath (equiv (reindex C σ) (reindex D σ))
      (equivSections _ _ ⟨e'.1,e'.2⟩) (equivSections _ _ ⟨d'.1,d'.2⟩)) :=
  retag (SeedEquivalencePaths.reindexedOfHomotopy σ e.1 d.1 H F hF G hG e.2 d.2)
    (congrArg (fun r => equivSections _ _ ⟨r.1,r.2⟩) he)
    (congrArg (fun r => equivSections _ _ ⟨r.1,r.2⟩) hd)

noncomputable def fresh :
    Term (homogeneousPath (equiv (reindex C σ) (reindex D σ))
      (equivSections _ _ ⟨e'.1,e'.2⟩) (equivSections _ _ ⟨d'.1,d'.2⟩)) :=
  EquivalencePaths.ofHomotopy e'.1 d'.1 H' F' hF' G' hG' e'.2 d'.2

attribute [local irreducible] restricted fresh SeedEquivalencePaths.reindexedOfHomotopy EquivalencePaths.ofHomotopy

include hH in
theorem bodies_eq :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex C σ) (reindex D σ))))
      (restricted σ e d H F hF G hG e' d' he hd)) =
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex C σ) (reindex D σ))))
      (fresh σ e' d' H' F' hF' G' hG')) := by
  unfold restricted fresh retag
  rw [SeedEquivalencePaths.map_relabel_body _ _
    (congrArg (fun r => equivSections _ _ ⟨r.1,r.2⟩) he)
    (congrArg (fun r => equivSections _ _ ⟨r.1,r.2⟩) hd)]
  have hL := SeedEquivalencePaths.reindexedOfHomotopy_project_body σ e.1 d.1 H F hF G hG e.2 d.2
  have hR := SeedEquivalencePaths.ofHomotopy_project_body e'.1 d'.1 H' F' hF' G' hG' e'.2 d'.2
  have hM := mapLine_congr (congrArg Sigma.fst he) (congrArg Sigma.fst hd)
    (homogeneousReindex H (liftSub C σ)) H' hH
  exact hL.trans (hM.trans hR.symm)

noncomputable def coherence :
    Term (homogeneousPath _ (restricted σ e d H F hF G hG e' d' he hd)
      (fresh σ e' d' H' F' hF' G' hG')) :=
  SeedEquivalencePaths.pathsOfEqualMapBodies F' hF' G' hG' _ _
    (restricted σ e d H F hF G hG e' d' he hd)
    (fresh σ e' d' H' F' hF' G' hG')
    (bodies_eq σ e d H F hF G hG e' d' he hd H' hH F' hF' G' hG')
end SquareKit.Cubical.Presheaf.GenericEquivalencePathReindex

end GenericReindexComparison
