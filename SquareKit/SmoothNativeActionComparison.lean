import SquareKit.SmoothNativeFunctor
import SquareKit.SheafGroupoidCompletionEquivalence

/-! Native action groupoids retain the all-parameter action coordinates. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid.Action.Comparison
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {n : ℕ} {G M : Type} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  [TopologicalSpace M] [ChartedSpace (Space n) M] [IsManifold (modelWithCorners n) ∞ M]
  [MulAction G M]
  (h : ∀ g : G, ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (fun x : M => g • x))

abbrev native := operations (n := n) (G := G) (M := M)
abbrev smooth := geometry h
abbrev realized := Realization.operations (native (G := G) (M := M)) (smooth h)
abbrev action := SheafGroupoidAction.operations (SmoothActionGroupoid.action h)

/-- Both composition maps use the same geometric pullback, with its proved change of model. -/
theorem composition_eq : Realization.composition (native (G := G) (M := M)) (smooth h) =
    SmoothActionGroupoid.compositionMap h := by
  let := SmoothActionGroupoid.composableCharts h
  let := SmoothActionGroupoid.composableManifold h
  have hc : (Realization.comparison (native (G := G) (M := M)) (smooth h)).hom =
      map (fromModel (f := SmoothActionGroupoid.target) (g := SmoothActionGroupoid.source) (smooth h).target_etale.contMDiff (smooth h).source_etale)
        (fromModel_smooth _ _) ≫ (SmoothActionGroupoid.composableIso h).hom := by
    apply pullback.hom_ext
    · erw [IsPullback.isoPullback_hom_fst, Category.assoc, SmoothActionGroupoid.composableIso_first,
        ← map_comp]
      rfl
    · erw [IsPullback.isoPullback_hom_snd, Category.assoc, SmoothActionGroupoid.composableIso_second,
        ← map_comp]
      rfl
  apply (cancel_epi (Realization.comparison (native (G := G) (M := M)) (smooth h)).hom).mp
  dsimp only [Realization.composition]
  rw [Iso.hom_inv_id_assoc, hc, Category.assoc, SmoothActionGroupoid.composableIso_compositionMap,
    ← map_comp]
  rfl

variable (X : Sheaf SmoothOpenSite.topology Type)

/-- Every generalized native arrow is sent to its actual group label and base map. -/
def toFunctor : (realized h).Object X ⥤ (action h).Object X where
  obj x := ⟨x.map⟩
  map a := ⟨a.map ≫ (SmoothActionGroupoid.arrowIso (d := n) (G := G) (M := M)).hom,
    by
      change (a.map ≫ _) ≫ SheafRelation.snd _ _ = _
      rw [Category.assoc, SmoothActionGroupoid.arrowIso_source]
      exact a.source,
    by
      change (a.map ≫ _) ≫ (SmoothManifoldAction.representation h).actionMap = _
      rw [Category.assoc, SmoothActionGroupoid.arrowIso_target]
      exact a.target⟩
  map_id x := by
    apply SheafGroupoid.Operations.Arrow.ext
    change (x.map ≫ SmoothActionGroupoid.unitMap) ≫ _ = _
    rw [Category.assoc, SmoothActionGroupoid.unitMap_arrowIso]
    ext U z
    exact Prod.ext (((SmoothOpenSite.constantLabel G).app U).hom.map_one) rfl
  map_comp a b := by
    apply SheafGroupoid.Operations.Arrow.ext
    change (pullback.lift a.map b.map _ ≫ Realization.composition _ _) ≫ _ =
      pullback.lift (a.map ≫ _) (b.map ≫ _) _ ≫ (action h).comp
    rw [composition_eq h, Category.assoc, SmoothActionGroupoid.compositionMap_arrowIso h, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · simp only [Category.assoc, SmoothActionGroupoid.arrowPairMap_first,
        pullback.lift_fst]
      erw [pullback.lift_fst_assoc]
    · simp only [Category.assoc, SmoothActionGroupoid.arrowPairMap_second,
        pullback.lift_snd]
      erw [pullback.lift_snd_assoc]

/-- The inverse on each full hom set uses the inverse geometric arrow representation. -/
def fullyFaithful : (toFunctor h X).FullyFaithful where
  preimage a := ⟨a.map ≫ (SmoothActionGroupoid.arrowIso (d := n) (G := G) (M := M)).inv,
    by
      have he := SmoothActionGroupoid.arrowIso_source (d := n) (G := G) (M := M)
      change (a.map ≫ _) ≫ ManifoldRealization.map SmoothActionGroupoid.source _ = _
      rw [← he]
      simpa only [Category.assoc, Iso.inv_hom_id_assoc, toFunctor] using a.source,
    by
      have he := SmoothActionGroupoid.arrowIso_target h
      change (a.map ≫ _) ≫ ManifoldRealization.map SmoothActionGroupoid.target _ = _
      rw [← he]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact a.target⟩
  map_preimage a := by apply SheafGroupoid.Operations.Arrow.ext; simp [toFunctor, Category.assoc]
  preimage_map a := by apply SheafGroupoid.Operations.Arrow.ext; simp [toFunctor, Category.assoc]

open scoped CategoryTheory.Pseudofunctor.StrongTrans

/-- The comparison commutes with restriction along every sheaf parameter map. -/
def transformation : (realized h).pseudofunctor ⟶ (action h).pseudofunctor where
  app X := (toFunctor h X.as.unop).toCatHom
  naturality _ := Iso.refl _
  naturality_naturality := by
    intro X Y a b k
    obtain rfl := LocallyDiscrete.eq_of_hom k
    have hk : k = 𝟙 a := Subsingleton.elim _ _
    subst k
    simp only [PrelaxFunctor.map₂_id]
    apply Cat.Hom₂.ext
    ext x
    simp
  naturality_id X := by
    cases X
    apply Cat.Hom₂.ext
    ext x
    dsimp [SheafGroupoid.Operations.pseudofunctor, SheafGroupoid.Operations.functor,
      CategoryTheory.Functor.toPseudofunctor', pseudofunctorOfIsLocallyDiscrete]
    simp
  naturality_comp a b := by
    rcases a with ⟨a⟩
    rcases b with ⟨b⟩
    apply Cat.Hom₂.ext
    ext x
    dsimp [SheafGroupoid.Operations.pseudofunctor, SheafGroupoid.Operations.functor,
      CategoryTheory.Functor.toPseudofunctor', pseudofunctorOfIsLocallyDiscrete]
    simp

/-- Object recovery is literal; the covering map can be the identity at every parameter. -/
theorem locallyGenerating : StackLocalGeneration.LocallyGenerating
    (SheafCover.topology (J := SmoothOpenSite.topology)) (transformation h) := by
  intro X x
  refine ⟨X, 𝟙 X, ?_, ⟨x.map⟩, ⟨Iso.refl _⟩⟩
  exact ⟨X, 𝟙 X, inferInstance, Sieve.ofArrows_mk _ _ ()⟩

/-- Completion retains every principal bundle and every map over an arbitrary sheaf base. -/
def bundleEquivalence : SheafGroupoid.Bundle.Principal (realized h) X ≌
    SheafGroupoid.Bundle.Principal (action h) X :=
  SheafGroupoid.Bundle.completeMapComponentEquivalence (transformation h)
    (fullyFaithful h) (locallyGenerating h) X

omit [TopologicalSpace G] [DiscreteTopology G] in
/-- A pointwise trivial smooth action remains trivial for every generalized group label. -/
theorem act_of_trivial (ht : ∀ (g : G) (x : M), g • x = x)
    (U : SmoothPresentationSite.Siteᵒᵖ)
    (g : (SmoothOpenSite.locallyConstantGroup G).obj.obj U) (x : (object n M).obj.obj U) :
    (SmoothActionGroupoid.action h).act U g x = x := by
  have he : (SmoothManifoldAction.representation h).actionMap =
      SheafRelation.snd (SmoothOpenSite.locallyConstantGroupSheaf G) (object n M) := by
    apply Sheaf.hom_ext
    apply ((SmoothOpenSite.topology.W_of_isLocallyBijective
      (SmoothConstantAction.labelMap (G := G) (object n M))).homEquiv
        (object n M).obj (object n M).property).injective
    ext V z
    change (SmoothManifoldAction.representation h).actionMap.hom.app V
      ((SmoothOpenSite.constantLabel G).app V z.1,z.2) = z.2
    rw [SmoothConstantAction.Representation.actionMap_constant]
    have hm : (SmoothManifoldAction.representation h).map z.1 = 𝟙 (object n M) := by
      change ManifoldRealization.map (fun x : M => z.1 • x) _ = _
      simp only [show (fun x : M => z.1 • x) = id from funext (ht z.1), map_id]
    rw [hm]
    rfl
  exact congrArg (fun f => f.hom.app U (g,x)) he

private theorem arrow_hext {L : SheafGroupoid.Operations SmoothOpenSite.topology}
    {Y : Sheaf SmoothOpenSite.topology Type} {x x' y y' : L.Object Y}
    (hx : x = x') (hy : y = y') (a : L.Arrow x y) (b : L.Arrow x' y') (hab : a.map = b.map) : HEq a b := by
  cases hx
  cases hy
  apply heq_of_eq
  apply SheafGroupoid.Operations.Arrow.ext
  exact hab

theorem identityFunctor : Functor.realizedFunctor (smooth h) (smooth h)
    (Functor.ident (native (G := G) (M := M))) X = 𝟭 ((realized h).Object X) := by
  have ho (x : (realized h).Object X) : (Functor.realizedFunctor (smooth h) (smooth h)
      (Functor.ident (native (G := G) (M := M))) X).obj x = x := by
    cases x
    simp only [Functor.realizedFunctor, Functor.ident, map_id]
    congr 1
  apply CategoryTheory.Functor.hext ho
  intro x y a
  apply arrow_hext (ho x) (ho y)
  change a.map ≫ ManifoldRealization.map id contMDiff_id = a.map
  rw [map_id]
  exact Category.comp_id _

/-- The native identity functor realizes the actual identity transformation. -/
def identityTransformation : Functor.realizedTransformation (smooth h) (smooth h)
    (Functor.ident (native (G := G) (M := M))) ≅ 𝟙 (realized h).pseudofunctor :=
  Pseudofunctor.StrongTrans.isoMk (fun Y => eqToIso
    (congrArg CategoryTheory.Functor.toCatHom (identityFunctor h Y.as.unop))) (by
      intro X Y a
      rcases a with ⟨a⟩
      apply Cat.Hom₂.ext
      ext x
      dsimp [Functor.realizedTransformation, SheafGroupoid.Operations.pseudofunctor,
        SheafGroupoid.Operations.functor, CategoryTheory.Functor.toPseudofunctor',
        pseudofunctorOfIsLocallyDiscrete]
      simp
      rw [CategoryTheory.eqToHom_map]
      exact Category.comp_id _)

end SquareKit.SmoothNativeGroupoid.Action.Comparison
