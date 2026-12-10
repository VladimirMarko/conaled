import SquareKit.Internal.Cubical.StructureMapNaturality.Substitution

section EquivalencePaths
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
namespace SquareKit.Cubical.Presheaf.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u}} {A B : Family Γ}
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
  (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g)
def mapPath := pathLam (EquivalencePaths.mapLine f g H)
  (EquivalencePaths.mapLine_zero f g H) (EquivalencePaths.mapLine_one f g H)
theorem ofHomotopy_project :
    homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B)))
      (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg) = mapPath f g H := by
  apply pathApp_injective
  simp only [homogeneousPathMap, EquivalencePaths.ofHomotopy, mapPath, pathApp_lam]
  rfl
theorem ofHomotopy_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B)))
      (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg)) = EquivalencePaths.mapLine f g H :=
  (congrArg pathApp (ofHomotopy_project f g H F hF G hG Ef Eg)).trans
    (pathApp_lam (EquivalencePaths.mapLine f g H)
      (EquivalencePaths.mapLine_zero f g H) (EquivalencePaths.mapLine_one f g H))
end SquareKit.Cubical.Presheaf.SeedEquivalencePaths
namespace SquareKit.Cubical.Presheaf.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ : Context.{u+1}} {A B : Family Γ}
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
noncomputable def pathsOfEqualMapPaths (z w : Term (equiv A B))
    (p q : Term (homogeneousPath (equiv A B) z w))
    (hp : homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B))) p =
      homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap A B))) q) :
    Term (homogeneousPath _ p q) := by
  let W := isEquiv (universalMap A B)
  let M := maps A B
  let K := mapsFilling F hF G
  let hK := mapsFilling_lawful F hF G hG
  let L := isEquivFilling (universalMap A B) (F.reindex (projection M)) (hF.reindex _)
    (G.reindex (projection M)) (hG.reindex _)
  let hL := isEquivFilling_lawful (universalMap A B) (F.reindex (projection M)) (hF.reindex _)
    (G.reindex (projection M)) (hG.reindex _)
  let pW := HomotopyLevels.isEquivIsProp (universalMap A B) (F.reindex (projection M)) (hF.reindex _)
    (G.reindex (projection M)) (hG.reindex _)
  let R := HomotopyLevels.pathMap (PropositionExtension.first W) z w
  let E := PropositionExtension.pathEquivalence W z w pW K hK L hL
  let C := equivFilling F hF G hG
  let hC := equivFilling_lawful F hF G hG
  let P := pathFilling (C.reindex (projection (interval Γ))) (hC.reindex _) z w
  let hP := pathFilling_lawful (C.reindex (projection (interval Γ))) (hC.reindex _) z w
  have he : Term.map R p = Term.map R q := by
    exact (StructureIdentity.Coherence.Coded.pathMap_eq _ _).trans
      (hp.trans (StructureIdentity.Coherence.Coded.pathMap_eq _ _).symm)
  have h : Term (homogeneousPath _ (Term.map R p) (Term.map R q)) := by
    rw [he]
    exact homogeneousRefl _
  exact StructureIdentity.Coherence.reflectPath R E P hP p q h
noncomputable def ofHomotopy_choices (f g : A ⟶ B)
    (H : Term (homogeneousPath (reindex B (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
    (F' : Filling A) (hF' : F'.Lawful) (G' : Filling B) (hG' : G'.Lawful)
    (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g) :
    Term (homogeneousPath _ (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg)
      (EquivalencePaths.ofHomotopy f g H F' hF' G' hG' Ef Eg)) :=
  pathsOfEqualMapPaths F hF G hG _ _ _ _
    ((ofHomotopy_project f g H F hF G hG Ef Eg).trans
      (ofHomotopy_project f g H F' hF' G' hG' Ef Eg).symm)
end SquareKit.Cubical.Presheaf.SeedEquivalencePaths
namespace SquareKit.Cubical.Presheaf.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ Θ : Context.{u}} (A B : Family Γ) (σ : Δ ⟶ Γ) (τ : Θ ⟶ Δ)
def mapPart {Ξ : Context.{u}} (ρ : Ξ ⟶ Γ) (s : Term (reindex (equiv A B) ρ)) : Term (reindex (maps A B) ρ) :=
  sigmaFst (B := reindex (isEquiv (universalMap A B)) (liftSub (maps A B) ρ)) s
theorem reindexIso_first (s : Term (reindex (equiv A B) (τ ≫ σ))) :
    mapPart (reindex A σ) (reindex B σ) τ (Term.map (Functor.whiskerLeft τ.mapElements (equivReindexIso A B σ).hom) s) =
      Term.map (Functor.whiskerLeft τ.mapElements (RecoveryMapFamilySubstitution.mapsIso (A := A) (B := B) σ).hom) (mapPart A B (τ ≫ σ) s) := by
  let S := equivReindexSections A B (τ ≫ σ)
  let e := S.symm s
  have h := congrArg (mapPart (reindex A σ) (reindex B σ) τ) (equivReindexIso_hom_reindex_sections A B σ τ s)
  have hr : mapReindexSections A B (τ ≫ σ) e.1 = mapPart A B (τ ≫ σ) s :=
    congrArg (mapPart A B (τ ≫ σ)) (S.apply_symm_apply s)
  exact h.trans ((RecoveryMapFamilySubstitution.mapSections_baseChange σ τ e.1).symm.trans
    (congrArg (Term.map (Functor.whiskerLeft τ.mapElements (RecoveryMapFamilySubstitution.mapsIso (A := A) (B := B) σ).hom)) hr))
variable {A B}
theorem mapLine_reindex (f g : A ⟶ B)
    (H : Term (homogeneousPath (reindex B (projection A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
      (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A)))) :
    Term.map (Functor.whiskerLeft (projection (interval Δ)).mapElements
      (RecoveryMapFamilySubstitution.mapsIso (A := A) (B := B) σ).hom)
      ((EquivalencePaths.mapLine f g H).reindex (liftSub (interval Γ) σ)) =
      EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
        (homogeneousReindex H (liftSub A σ)) := by
  apply Term.ext
  intro x
  apply PiElement.ext
  intro y k a
  rfl
end SquareKit.Cubical.Presheaf.SeedEquivalencePaths
namespace SquareKit.Cubical.Presheaf.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u}} {A B : Family Γ} (σ : Δ ⟶ Γ)
  (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
  (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g)
theorem ofHomotopy_reindex_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex A σ) (reindex B σ))))
      (homogeneousPathMap (equivReindexIso A B σ).hom
        (homogeneousReindex (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg) σ))) =
      EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
        (homogeneousReindex H (liftSub A σ)) := by
  simp only [homogeneousPathMap, pathApp_lam, homogeneousReindex, pathApp_reindex]
  change mapPart (reindex A σ) (reindex B σ) (projection (interval Δ))
    (Term.map (Functor.whiskerLeft (projection (interval Δ)).mapElements (equivReindexIso A B σ).hom)
      ((pathApp (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg)).reindex (liftSub (interval Γ) σ))) = _
  rw [reindexIso_first]
  simp only [EquivalencePaths.ofHomotopy, pathApp_lam]
  exact mapLine_reindex σ f g H
end SquareKit.Cubical.Presheaf.SeedEquivalencePaths
namespace SquareKit.Cubical.Presheaf.SeedEquivalencePaths
open CategoryTheory EquivalenceFamilies
universe u
variable {Γ Δ : Context.{u+1}} {A B : Family Γ} (σ : Δ ⟶ Γ)
attribute [local irreducible] EquivalencePaths.ofHomotopy equivReindexIso
theorem equivEndpoint_reindex (f : A ⟶ B) (E : HomotopyEquivalence f) :
    Term.map (equivReindexIso A B σ).hom ((equivSections A B ⟨f,E⟩).reindex σ) =
      equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩ := by
  have h : equivReindexSections A B σ ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩ =
      (equivSections A B ⟨f,E⟩).reindex σ := by
    exact (equivReindexSections_comp A B (𝟙 Γ) σ f E).trans
      (congrArg (fun t => t.reindex σ) (equivReindexSections_id A B f E))
  calc
    Term.map (equivReindexIso A B σ).hom ((equivSections A B ⟨f,E⟩).reindex σ) =
        Term.map (equivReindexIso A B σ).hom (equivReindexSections A B σ
          ⟨Functor.whiskerLeft σ.mapElements f, E.reindex σ⟩) := congrArg (Term.map (equivReindexIso A B σ).hom) h.symm
    _ = _ := equivReindexIso_hom_encode A B σ _ _
variable (f g : A ⟶ B)
  (H : Term (homogeneousPath (reindex B (projection A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements f) (generic A))
    (Term.map (Functor.whiskerLeft (projection A).mapElements g) (generic A))))
  (F : Filling A) (hF : F.Lawful) (G : Filling B) (hG : G.Lawful)
  (Ef : HomotopyEquivalence f) (Eg : HomotopyEquivalence g)
noncomputable def reindexedOfHomotopy :
    Term (homogeneousPath (equiv (reindex A σ) (reindex B σ))
      (equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements f, Ef.reindex σ⟩)
      (equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements g, Eg.reindex σ⟩)) := by
  let p := homogeneousPathMap (equivReindexIso A B σ).hom
    (homogeneousReindex (EquivalencePaths.ofHomotopy f g H F hF G hG Ef Eg) σ)
  exact pathLam (pathApp p) ((pathApp_zero p).trans (equivEndpoint_reindex σ f Ef))
    ((pathApp_one p).trans (equivEndpoint_reindex σ g Eg))
theorem map_relabel_body {Ξ : Context.{u+1}} {C D : Family Ξ} (f : C ⟶ D)
    {a b a' b' : Term C} (p : Term (homogeneousPath C a b)) (ha : a = a') (hb : b = b') :
    pathApp (homogeneousPathMap f (pathLam (pathApp p) ((pathApp_zero p).trans ha) ((pathApp_one p).trans hb))) =
      pathApp (homogeneousPathMap f p) := by
  cases ha
  cases hb
  rw [pathLam_app]
theorem reindexedOfHomotopy_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex A σ) (reindex B σ))))
      (reindexedOfHomotopy σ f g H F hF G hG Ef Eg)) =
      EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
        (homogeneousReindex H (liftSub A σ)) := by
  unfold reindexedOfHomotopy
  rw [map_relabel_body _ _ (equivEndpoint_reindex σ f Ef) (equivEndpoint_reindex σ g Eg)]
  exact ofHomotopy_reindex_project_body σ f g H F hF G hG Ef Eg
attribute [local irreducible] reindexedOfHomotopy
noncomputable def pathsOfEqualMapBodies {Ξ : Context.{u+1}} {C D : Family Ξ}
    (FC : Filling C) (hFC : FC.Lawful) (FD : Filling D) (hFD : FD.Lawful)
    (z w : Term (equiv C D)) (p q : Term (homogeneousPath (equiv C D) z w))
    (h : pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap C D))) p) =
      pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap C D))) q)) :
    Term (homogeneousPath _ p q) :=
  pathsOfEqualMapPaths FC hFC FD hFD z w p q (pathApp_injective h)
attribute [local irreducible] pathsOfEqualMapPaths pathsOfEqualMapBodies HomotopyEquivalence.reindex
noncomputable def rebuiltOfHomotopy :
    Term (homogeneousPath (equiv (reindex A σ) (reindex B σ))
      (equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements f, Ef.reindex σ⟩)
      (equivSections (reindex A σ) (reindex B σ) ⟨Functor.whiskerLeft σ.mapElements g, Eg.reindex σ⟩)) :=
  EquivalencePaths.ofHomotopy (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
    (homogeneousReindex H (liftSub A σ)) (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ)
    (Ef.reindex σ) (Eg.reindex σ)
attribute [local irreducible] rebuiltOfHomotopy
theorem rebuiltOfHomotopy_project_body :
    pathApp (homogeneousPathMap (PropositionExtension.first (isEquiv (universalMap (reindex A σ) (reindex B σ))))
      (rebuiltOfHomotopy σ f g H F hF G hG Ef Eg)) =
      EquivalencePaths.mapLine (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
        (homogeneousReindex H (liftSub A σ)) := by
  unfold rebuiltOfHomotopy
  exact ofHomotopy_project_body (Functor.whiskerLeft σ.mapElements f) (Functor.whiskerLeft σ.mapElements g)
    (homogeneousReindex H (liftSub A σ)) (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ)
    (Ef.reindex σ) (Eg.reindex σ)
noncomputable def ofHomotopy_reindex_coherence :
    Term (homogeneousPath _ (reindexedOfHomotopy σ f g H F hF G hG Ef Eg)
      (rebuiltOfHomotopy σ f g H F hF G hG Ef Eg)) :=
  pathsOfEqualMapBodies (F.reindex σ) (hF.reindex σ) (G.reindex σ) (hG.reindex σ) _ _
    (reindexedOfHomotopy σ f g H F hF G hG Ef Eg) (rebuiltOfHomotopy σ f g H F hF G hG Ef Eg)
    ((reindexedOfHomotopy_project_body σ f g H F hF G hG Ef Eg).trans
      (rebuiltOfHomotopy_project_body σ f g H F hF G hG Ef Eg).symm)
end SquareKit.Cubical.Presheaf.SeedEquivalencePaths

end EquivalencePaths
