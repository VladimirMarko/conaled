import SquareKit.Internal.Cubical.CartesianNativeStructureCoherence

/-! Binary composition for preservation of native structures. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.Cartesian.StructureIdentity.Native
open CategoryTheory SquareKit.StructureIdentity Glue Coherence
universe u
variable {Γ : Context.{u+1}}

/-- Evaluate the second preservation at the image of the first generic argument. -/
private noncomputable def atImage (D E : Description.{u}) {A B C : Family Γ}
    (f : A ⟶ B) (g : B ⟶ A) (h : B ⟶ C) (k : C ⟶ B)
    (t : Term (family (.function D E) B)) (v : Term (family (.function D E) C))
    (q : Term (preserves (.function D E) h k t v)) :
    let π := projection (family D A)
    let a := generic (family D A)
    let b := Term.map (Functor.whiskerLeft π.mapElements (action D f g)) a
    let c := Term.map (Functor.whiskerLeft π.mapElements (action D (f ≫ h) (k ≫ g))) a
    Term (preserves E (Functor.whiskerLeft π.mapElements h) (Functor.whiskerLeft π.mapElements k)
      (Term.map (reindexIso E B π).hom (applyOver t π b))
      (Term.map (reindexIso E C π).hom (applyOver v π c))) := by
  let ρ := projection (family D B)
  let b := generic (family D B)
  let c := Term.map (Functor.whiskerLeft ρ.mapElements (action D h k)) b
  let σ := PiDomain.baseMap (action D f g)
  have r := Term.map (preservesReindexIso E (Functor.whiskerLeft ρ.mapElements h)
    (Functor.whiskerLeft ρ.mapElements k)
    (Term.map (reindexIso E B ρ).hom (applyOver t ρ b))
    (Term.map (reindexIso E C ρ).hom (applyOver v ρ c)) σ).hom
    (Term.reindex (app q) σ)
  erw [reindexIso_comp_map E ρ σ (applyOver t ρ b),
    reindexIso_comp_map E ρ σ (applyOver v ρ c)] at r
  dsimp only
  rw [action_comp]
  exact r

/-- Only the final carrier needs filling for explicit composition. -/
noncomputable def preservesComp (D : Description.{u}) {Γ : Context.{u+1}}
    {A B C : Family Γ} (f : A ⟶ B) (g : B ⟶ A) (h : B ⟶ C) (k : C ⟶ B)
    (s : Term (family D A)) (t : Term (family D B)) (v : Term (family D C))
    (p : Term (preserves D f g s t)) (q : Term (preserves D h k t v))
    (F : Filling C) (hF : F.Lawful) : Term (preserves D (f ≫ h) (k ≫ g) s v) :=
  match D with
  | .carrier => homogeneousConcat F hF (homogeneousPathMap h p) q
  | .fixed S =>
    let G := filling (.fixed S) F hF
    homogeneousConcat G.val G.property p q
  | .product D E =>
    sigmaIntro (preservesComp D f g h k (sigmaFst s) (sigmaFst t) (sigmaFst v)
        (sigmaFst p) (sigmaFst q) F hF)
      (preservesComp E f g h k (sigmaSnd s) (sigmaSnd t) (sigmaSnd v)
        (sigmaSnd p) (sigmaSnd q) F hF)
  | .function D E =>
    let π := projection (family D A)
    lam (preservesComp E (Functor.whiskerLeft π.mapElements f)
      (Functor.whiskerLeft π.mapElements g) (Functor.whiskerLeft π.mapElements h)
      (Functor.whiskerLeft π.mapElements k) _ _ _ (app p) (atImage D E f g h k t v q)
      (F.reindex π) (hF.reindex π))

open EquivalenceFamilies
variable {A B C : Family Γ}

/-- Preservation as a family over the possible reverse maps. -/
private def overInverse (D : Description.{u}) (f : A ⟶ B)
    (s : Term (family D A)) (t : Term (family D B)) : Family (total (maps B A)) :=
  let π := projection (maps B A)
  preserves D (Functor.whiskerLeft π.mapElements f) (universalMap B A)
    (reindexTerm D s π) (reindexTerm D t π)

private noncomputable def inverseFiber (D : Description.{u}) (f : A ⟶ B) (g : B ⟶ A)
    (s : Term (family D A)) (t : Term (family D B)) :
    reindex (overInverse D f s t) (pair (𝟙 Γ) (encodeMap g)) ≅ preserves D f g s t := by
  let π := projection (maps B A)
  let σ := pair (A := maps B A) (𝟙 Γ) (encodeMap g)
  have i := preservesReindexIso D (Functor.whiskerLeft π.mapElements f) (universalMap B A)
    (reindexTerm D s π) (reindexTerm D t π) σ
  erw [reindexTerm_comp, reindexTerm_comp,
    reindexTerm_id D s, reindexTerm_id D t] at i
  exact i

private noncomputable def alongPath {X : Family Γ} (Y : Family (total X))
    (F : Filling Y) {x y : Term X} (p : Term (homogeneousPath X x y))
    (a : Term (reindex Y (pair (𝟙 Γ) x))) : Term (reindex Y (pair (𝟙 Γ) y)) := by
  let σ := pair (projection (interval Γ)) (pathApp p)
  have e₀ : endpointSub Γ false ≫ σ = pair (𝟙 Γ) x :=
    congrArg (pair (A := X) (𝟙 Γ)) (pathApp_zero p)
  have e₁ : endpointSub Γ true ≫ σ = pair (𝟙 Γ) y :=
    congrArg (pair (A := X) (𝟙 Γ)) (pathApp_one p)
  exact Term.map (eqToHom (congrArg (reindex Y) e₁))
    (Term.map (IntervalTransport.map (F.reindex σ) (endpoint Γ false) (endpoint Γ true))
      (Term.map (eqToHom (congrArg (reindex Y) e₀.symm)) a))

/-- Transport all fields, including negative occurrences inside function domains. -/
noncomputable def changeInverse (D : Description.{u}) (f : A ⟶ B) {g g' : B ⟶ A}
    (s : Term (family D A)) (t : Term (family D B))
    (FA : Filling A) (hFA : FA.Lawful) (FB : Filling B) (hFB : FB.Lawful)
    (p : MapPath g g') (a : Term (preserves D f g s t)) :
    Term (preserves D f g' s t) :=
  let π := projection (maps B A)
  let F := preservesFilling D (Functor.whiskerLeft π.mapElements f) (universalMap B A)
    (reindexTerm D s π) (reindexTerm D t π)
    (FA.reindex π) (hFA.reindex π) (FB.reindex π) (hFB.reindex π)
  Term.map (inverseFiber D f g' s t).hom (alongPath (overInverse D f s t) F.val p
    (Term.map (inverseFiber D f g s t).inv a))

variable {f : A ⟶ B} {h : B ⟶ C}

/-- Insert the composite's left homotopy, then cancel each supplied right
homotopy. No equality between selected inverses is required. -/
noncomputable def inverseComparison
    (e : HomotopyEquivalence f) (d : HomotopyEquivalence h) (w : HomotopyEquivalence (f ≫ h))
    (FA : Filling A) (hFA : FA.Lawful) (FC : Filling C) (hFC : FC.Lawful) :
    MapPath (d.selectedInverse ≫ e.selectedInverse) w.selectedInverse := by
  let L : MapPath ((f ≫ h) ≫ w.selectedInverse) (𝟙 A) :=
    EquivalencePaths.mapPath _ _ (Selected.left w)
  let R : MapPath (e.selectedInverse ≫ f) (𝟙 B) :=
    EquivalencePaths.mapPath _ _ (Selected.right e)
  let S : MapPath (d.selectedInverse ≫ h) (𝟙 C) :=
    EquivalencePaths.mapPath _ _ (Selected.right d)
  let p := homogeneousReverse (Coherence.mapsFilling FC hFC FA)
    (Coherence.mapsFilling_lawful FC hFC FA hFA) (MapPath.whisker L (d.selectedInverse ≫ e.selectedInverse) (𝟙 A))
  let q := MapPath.whisker R d.selectedInverse (h ≫ w.selectedInverse)
  let r := MapPath.whisker S (𝟙 C) w.selectedInverse
  exact MapPath.trans (MapPath.trans p q FC hFC FA hFA) r FC hFC FA hFA

/-- The two endpoint fillings suffice for a separately supplied composite
witness. Neither a middle filling nor universe admission is required. -/
noncomputable def preservesCompWith (D : Description.{u})
    (e : HomotopyEquivalence f) (d : HomotopyEquivalence h) (w : HomotopyEquivalence (f ≫ h))
    (s : Term (family D A)) (t : Term (family D B)) (v : Term (family D C))
    (p : Term (preserves D f e.selectedInverse s t))
    (q : Term (preserves D h d.selectedInverse t v))
    (FA : Filling A) (hFA : FA.Lawful) (FC : Filling C) (hFC : FC.Lawful) :
    Term (preserves D (f ≫ h) w.selectedInverse s v) :=
  changeInverse D _ s v FA hFA FC hFC (inverseComparison e d w FA hFA FC hFC)
    (preservesComp D _ _ _ _ s t v p q FC hFC)

/-- Package the composite with the caller's complete fiber data. -/
noncomputable def structuredCompWith (D : Description.{u})
    (e : HomotopyEquivalence f) (d : HomotopyEquivalence h) (w : HomotopyEquivalence (f ≫ h))
    (s : Term (family D A)) (t : Term (family D B)) (v : Term (family D C))
    (p : Term (preserves D f e.selectedInverse s t))
    (q : Term (preserves D h d.selectedInverse t v))
    (FA : Filling A) (hFA : FA.Lawful) (FC : Filling C) (hFC : FC.Lawful) :
    Term (equivalences D s v) :=
  sigmaIntro (equivSections A C ⟨f ≫ h, w⟩)
    (Term.map (suppliedEquivalenceFiberIso D (f ≫ h) w s v).inv
      (preservesCompWith D e d w s t v p q FA hFA FC hFC))

/-- Recover the pointed endomorphism client with its supplied composite,
without identifying the independently constructed preservation paths. -/
example {s : PointedEndomorphism A} {t : PointedEndomorphism B} {v : PointedEndomorphism C}
    (e : Coherence.Equivalence s t) (d : Coherence.Equivalence t v)
    (w : HomotopyEquivalence (e.map ≫ d.map))
    (FA : Filling A) (hFA : FA.Lawful) (FC : Filling C) (hFC : FC.Lawful) :
    sigmaFst (structuredCompWith description e.witness d.witness w s.fields t.fields v.fields
      e.preservation d.preservation FA hFA FC hFC) =
      sigmaFst (e.compWith d w FA hFA FC hFC).native := by
  simp only [structuredCompWith, Coherence.Equivalence.native, sigmaFst_intro]
  rfl

end SquareKit.Cubical.Cartesian.StructureIdentity.Native
