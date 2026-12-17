import Applications.Geometry.OrderedPatchGeometry

/-! # The band scheme of ordered Plücker charts -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CategoryTheory CategoryTheory.Limits PointedMonoidSpectrum
universe u
namespace Applications.Matroid.PluckerBand
variable {E : Type u} [Finite E] {r : ℕ} (i j k : Fin r → E)

theorem diagonal_range : Set.range (patchι i {i,i}).hom.hom.base = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q
  apply (mem_patch_range _).mpr
  intro l hl
  have he : l = i := by simpa using hl
  rw [he,chartCoordinate_self,basicOpen_one]
  exact Set.mem_univ _

theorem triple_range :
    Set.range (patchι i {i,j,k}).hom.hom.base =
      Set.range (patchι i {i,j}).hom.hom.base ∩ Set.range (patchι i {i,k}).hom.hom.base := by
  ext q
  erw [Set.mem_inter_iff,mem_patch_range,mem_patch_range,mem_patch_range]
  simp only [Set.forall_mem_insert,Set.forall_mem_singleton]
  tauto

/-- A triple uses a single simultaneous localization. -/
def atlas (E : Type u) [Finite E] (r : ℕ) : BandSpace.OpenAtlas (Fin r → E) where
  chart := chartSpace
  pair i j := patchSpace i {i,j}
  triple i j k := patchSpace i {i,j,k}
  ι i j := patchι i {i,j}
  swap i j := patchMap i (by simp) (by grind)
  left i j k := patchMap i (by simp) (by grind)
  right i j k := patchMap i (by simp) (by grind)
  rotate i j k := patchMap i (by simp) (by grind)
  inclusion _ _ := patchι_open _ _
  diagonal := diagonal_range
  identity _ := patchMap_self _
  restriction i j k := by
    rw [patchMap_lift]
    exact BandSpace.liftOpen_open _ _ _
  square i j k := by rw [patchMap_fac,patchMap_fac]
  intersection i j k := by
    rw [patchMap_lift,BandSpace.liftOpen_range,triple_range]
    ext x
    exact and_iff_right ⟨x,rfl⟩
  compatibility i j k := by rw [patchMap_comp,patchMap_comp]
  cocycle i j k := by rw [patchMap_comp,patchMap_comp,patchMap_self]

def geometry (E : Type u) [Finite E] (r : ℕ) : BandSpace.Space.{u} :=
  BandSpace.glue (atlas E r).glueData

def geometryScheme (E : Type u) [Finite E] (r : ℕ) : BandSpace.Scheme.{u} :=
  BandSpace.Scheme.glued (atlas E r).glueData
    (fun i => BandSpace.locallyAffine_affine (BandCat.of (ChartAlgebra i)))

def geometryChart : chartSpace i ⟶ geometry E r :=
  BandSpace.glueι (atlas E r).glueData i

instance geometryChart_open : BandSpace.IsOpenImmersion (geometryChart i) :=
  BandSpace.glueι_open (atlas E r).glueData i

theorem covers (x : (geometry E r).toMonoid) :
    ∃ i : Fin r → E, ∃ p, (geometryChart i).hom.hom.base p = x :=
  BandSpace.glueι_jointly_surjective (atlas E r).glueData x

def overlapIsLimit := BandSpace.gluePullbackIsLimit (atlas E r).glueData i j

theorem compatible :
    patchι i {i,j} ≫ geometryChart i =
      patchMap i (show j ∈ ({i,j} : Set _) by simp) (show ({j,i} : Set _) ⊆ {i,j} by grind) ≫
        patchι j {j,i} ≫ geometryChart j := by
  apply BandSpace.toBand.map_injective
  exact ((atlas E r).glueData.toGlueData.glue_condition i j).symm

open Coefficients

omit [Finite E] in
theorem injective_of_point (x : (chartSpace i).toMonoid) : Function.Injective i := by
  let p : Prime (ChartAlgebra i) := x
  have : Nontrivial (ChartAlgebra i) := ⟨0,1,fun h => p.one_not_mem' (h ▸ p.zero_mem')⟩
  exact (chartHomEquiv i (Hom.id _)).injective

theorem repeated_empty (h : ¬ Function.Injective i) :
    Set.range (geometryChart i).hom.hom.base = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro _ ⟨x,rfl⟩
  exact h (injective_of_point i x)

theorem overrank (h : Nat.card E < r) : IsEmpty (geometry E r).toMonoid := by
  refine ⟨fun x => ?_⟩
  obtain ⟨i,q,_⟩ := covers x
  exact h.not_ge (by simpa using Nat.card_le_card_of_injective i (injective_of_point i q))

theorem range_subset_of_unit (h : IsUnit (chartCoordinate i j)) :
    Set.range (geometryChart i).hom.hom.base ⊆ Set.range (geometryChart j).hom.hom.base := by
  rintro _ ⟨x,rfl⟩
  have hx : x ∈ Set.range (patchι i {i,j}).hom.hom.base := by
    apply (mem_patch_range _).mpr
    rintro k (rfl|hk)
    · rw [chartCoordinate_self,basicOpen_one]
      exact Set.mem_univ _
    rw [Set.mem_singleton_iff.mp hk,basicOpen_eq_univ_of_isUnit h]
    exact Set.mem_univ _
  obtain ⟨y,rfl⟩ := hx
  exact ⟨_,congrArg (fun f => f.hom.hom.base y) (compatible i j).symm⟩

theorem permute_range (σ : Equiv.Perm (Fin r)) :
    Set.range (geometryChart (i ∘ σ)).hom.hom.base = Set.range (geometryChart i).hom.hom.base := by
  have sub (j : Fin r → E) (τ : Equiv.Perm (Fin r)) :=
    range_subset_of_unit j (j ∘ τ) ((chartHomEquiv j (Hom.id _)).permute_unit τ)
  refine Set.Subset.antisymm ?_ (sub i σ)
  have h := sub (i ∘ σ) σ.symm
  rwa [show (i ∘ σ) ∘ σ.symm = i by ext; simp] at h

/-- On the whole permuted chart the change of pivot multiplies every
coordinate by the sign of the permutation. -/
def permuteHom (σ : Equiv.Perm (Fin r)) :
    Hom (ChartAlgebra (i ∘ σ)) (ChartAlgebra i) :=
  let q := chartHomEquiv i (Hom.id _)
  (chartHomEquiv _).symm (q.val.normalize _ (q.permute_unit σ))

omit [Finite E] in
theorem permuteHom_coordinate (σ : Equiv.Perm (Fin r)) :
    permuteHom i σ (chartCoordinate (i ∘ σ) j) =
      FreeBand.signMap (Equiv.Perm.sign σ) * chartCoordinate i j := by
  rw [permuteHom,chartHomEquiv_symm_coordinate,Chart.permute]
  rfl

variable {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
  {i j : Fin r → E}

def realize (q : Chart i B) : BandScheme.affine B ⟶ geometry E r :=
  BandScheme.specMap ((chartHomEquiv i).symm q) ≫ geometryChart i

theorem realize_natural {C : Type u} [CommMonoidWithZero C] [NullRelation C] [Band C]
    (q : Chart i B) (f : Hom B C) : BandScheme.specMap f ≫ realize q = realize (q.map f) := by
  unfold realize
  rw [← Category.assoc,← BandScheme.specMap_comp]
  congr 2
  apply (chartHomEquiv i).injective
  rw [Equiv.apply_symm_apply]
  change (chartHomEquiv i ((chartHomEquiv i).symm q)).map f = _
  rw [Equiv.apply_symm_apply]

theorem realize_universal (i : Fin r → E) :
    realize (chartHomEquiv i (Hom.id _)) = geometryChart i := by
  rw [realize,Equiv.symm_apply_apply,BandScheme.specMap_id,Category.id_comp]

theorem realize_normalize (q : Chart i B) (h : IsUnit (q.val.val j)) :
    realize q = realize (q.val.normalize j h) := by
  let p : Patch i {i,j} B := ⟨q,by
    rintro k (rfl|hk)
    · rw [q.property]; exact isUnit_one
    rwa [Set.mem_singleton_iff.mp hk]⟩
  let f := (patchHomEquiv i {i,j}).symm p
  have he : patchHomEquiv i {i,j} f = p := Equiv.apply_symm_apply _ _
  have key (k : Fin r → E) (U : Set (Fin r → E)) (g : Hom (PatchAlgebra k U) B) :
      BandScheme.specMap g ≫ patchι k U ≫ geometryChart k =
        realize (patchHomEquiv k U g).val := by
    rw [realize,patchι,← Category.assoc,← BandScheme.specMap_comp]
    change _ = BandScheme.specMap ((chartHomEquiv k).symm (chartHomEquiv k _)) ≫ _
    rw [Equiv.symm_apply_apply]
    rfl
  have ht := congrArg (fun m => BandScheme.specMap f ≫ m) (compatible i j)
  rw [key,he,patchMap,Category.assoc,← Category.assoc,← BandScheme.specMap_comp,
    ← Category.assoc,← BandScheme.specMap_comp,key,restrictPatch_evaluation,
    transition_evaluation,he] at ht
  exact ht

theorem permute_fac (i : Fin r → E) (σ : Equiv.Perm (Fin r)) :
    BandScheme.specMap (permuteHom i σ) ≫ geometryChart (i ∘ σ) = geometryChart i :=
  (realize_normalize (chartHomEquiv i (Hom.id _))
    ((chartHomEquiv i (Hom.id _)).permute_unit σ)).symm.trans (realize_universal i)

/-- Construct a morphism from its values on normalized tuples over
affine tests. Naturality and independence of pivot imply gluing. -/
structure ChartMaps (E : Type u) (r : ℕ) (X : BandSpace.Space.{u}) where
  app : ∀ {i : Fin r → E} {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B],
    Chart i B → (BandScheme.affine B ⟶ X)
  natural : ∀ {i : Fin r → E} {B C : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
    [CommMonoidWithZero C] [NullRelation C] [Band C] (q : Chart i B) (f : Hom B C),
    BandScheme.specMap f ≫ app q = app (q.map f)
  normalize : ∀ {i j : Fin r → E} {B : Type u} [CommMonoidWithZero B] [NullRelation B] [Band B]
    (q : Chart i B) (h : IsUnit (q.val.val j)), app q = app (q.val.normalize j h)

namespace ChartMaps
variable {X : BandSpace.Space.{u}} (F : ChartMaps E r X)

def onChart (i : Fin r → E) : chartSpace i ⟶ X := F.app (chartHomEquiv i (Hom.id _))

omit [Finite E] in
theorem onChart_spec (f : Hom (ChartAlgebra i) B) :
    BandScheme.specMap f ≫ F.onChart i = F.app (chartHomEquiv i f) :=
  F.natural _ f

omit [Finite E] in
theorem agree (i j : Fin r → E) :
    patchι i {i,j} ≫ F.onChart i =
      patchMap i (show j ∈ ({i,j} : Set _) by simp) (show ({j,i} : Set _) ⊆ {i,j} by grind) ≫
        patchι j {j,i} ≫ F.onChart j := by
  rw [patchι,patchι,patchMap,Category.assoc,← Category.assoc _ _ (F.onChart j),
    ← BandScheme.specMap_comp,restrictPatch_unit,← Category.assoc,← BandScheme.specMap_comp,
    F.onChart_spec,F.onChart_spec]
  let p := patchHomEquiv i {i,j} (Hom.id (PatchAlgebra i {i,j}))
  have he := transition_evaluation (j := i) (show j ∈ ({i,j} : Set _) by simp)
    (Hom.id (PatchAlgebra i {i,j}))
  exact (F.normalize p.val (p.property j (by simp))).trans
    (congrArg (fun q => F.app q.val) he.symm)

def desc : geometry E r ⟶ X :=
  BandSpace.glueDesc (atlas E r).glueData F.onChart
    (fun i j => congrArg (fun f => BandSpace.toBand.map f) (F.agree i j))

theorem chart_desc (i : Fin r → E) : geometryChart i ≫ F.desc = F.onChart i :=
  BandSpace.glueι_desc (atlas E r).glueData F.onChart
    (fun i j => congrArg (fun f => BandSpace.toBand.map f) (F.agree i j)) i

theorem realize_desc (q : Chart i B) : realize q ≫ F.desc = F.app q := by
  rw [realize,Category.assoc,F.chart_desc,F.onChart_spec,Equiv.apply_symm_apply]

end ChartMaps
/-- In rank zero the unique normalized chart covers the entire space,
including when the label type is empty. -/
def rankZeroIso (i : Fin 0 → E) : chartSpace i ≅ geometry E 0 := by
  let g : geometry E 0 ⟶ geometry E 0 := 𝟙 _
  have hr : Set.range g.hom.hom.base ⊆
      Set.range (geometryChart i).hom.hom.base := by
    intro x _
    obtain ⟨j,y,hy⟩ := covers x
    rw [Subsingleton.elim i j]
    exact ⟨y,hy⟩
  refine ⟨geometryChart i,BandSpace.liftOpen _ _ hr,?_,BandSpace.liftOpen_fac _ _ _⟩
  apply (cancel_mono (geometryChart i)).mp
  rw [Category.assoc,BandSpace.liftOpen_fac]
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Applications.Matroid.PluckerBand
