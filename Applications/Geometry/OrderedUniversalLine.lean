import Applications.Geometry.OrderedFamilyClassifier

/-! # The universal line from the ordered transition ratios -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand
variable {E : Type u} {r : ℕ}
variable [Finite E]
def universalOpen (j : Fin r → E) : Opens (geometry E r).toMonoid := BandSpace.openImage (geometryChart j)
theorem universalOpen_cover (x : (geometry E r).toMonoid) : ∃ j, x ∈ universalOpen j := by
  obtain ⟨j, p, hp⟩ := covers x
  exact ⟨j, p, hp⟩
def universalProjection (j : Fin r → E) {V : Opens (geometry E r).toMonoid} (h : V ≤ universalOpen j) :
    BandSpace.openRestrict (geometry E r) V ⟶ chartSpace j :=
  BandSpace.liftOpen (geometryChart j) (BandSpace.openInclusion (geometry E r) V) (by
    rintro _ ⟨x, rfl⟩; exact h x.property)
theorem universalProjection_fac (j : Fin r → E) {V : Opens (geometry E r).toMonoid} (h : V ≤ universalOpen j) :
    universalProjection j h ≫ geometryChart j = BandSpace.openInclusion (geometry E r) V :=
  BandSpace.liftOpen_fac _ _ _
theorem universalProjection_restrict (j : Fin r → E) {V W : Opens (geometry E r).toMonoid}
    (h : V ≤ W) (hW : W ≤ universalOpen j) :
    BandSpace.openRestrictionMap (geometry E r) h ≫ universalProjection j hW =
      universalProjection j (h.trans hW) := by
  apply (cancel_mono (geometryChart j)).mp
  rw [Category.assoc, universalProjection_fac, BandSpace.openRestrictionMap_fac, universalProjection_fac]

def universalChart (j : Fin r → E) (V : Opens (geometry E r).toMonoid) (h : V ≤ universalOpen j) :
    Chart j ((geometry E r).enrichment.obj V) :=
  (affineTargetChartEquiv (BandSpace.LocallyAffine.of_openImmersion
    (BandSpace.openInclusion (geometry E r) V) (geometryScheme E r).locallyAffine) j
      (universalProjection j h)).map (BandSpace.openSectionsIso (geometry E r) V).inv

theorem universalChart_restrict (j : Fin r → E) {V W : Opens (geometry E r).toMonoid}
    (h : V ≤ W) (hW : W ≤ universalOpen j) :
    (universalChart j W hW).map ((geometry E r).enrichment.presheaf.map (homOfLE h).op) =
      universalChart j V (h.trans hW) := by
  apply Subtype.ext
  apply Point.ext
  intro i
  change (geometry E r).enrichment.presheaf.map (homOfLE h).op
    ((BandSpace.openSectionsIso (geometry E r) W).inv
      (BandAffineMaps.bandGlobalPull (universalProjection j hW) (chartCoordinate j i))) = _
  rw [BandSpace.openSectionsIso_inv_naturality]
  have he := congrArg BandAffineMaps.bandGlobalPull (universalProjection_restrict j h hW)
  rw [BandAffineMaps.bandGlobalPull_comp] at he
  exact congrArg (fun f => (BandSpace.openSectionsIso (geometry E r) V).inv (f (chartCoordinate j i))) he

theorem universal_overlap (j k : Fin r → E) (V : Opens (geometry E r).toMonoid)
    (hj : V ≤ universalOpen j) (hk : V ≤ universalOpen k) :
    ∃ hu : IsUnit ((universalChart j V hj).val.val k),
      (universalChart j V hj).val.normalize k hu = universalChart k V hk := by
  obtain ⟨hu, he⟩ := rechart_of_maps_agree
    (BandSpace.LocallyAffine.of_openImmersion (BandSpace.openInclusion (geometry E r) V) (geometryScheme E r).locallyAffine)
    j k (universalProjection j hj) (universalProjection k hk)
    (by rw [universalProjection_fac, universalProjection_fac])
  refine ⟨hu.map (BandSpace.openSectionsIso (geometry E r) V).inv.toMonoidWithZeroHom, ?_⟩
  exact (Point.normalize_map (affineTargetChartEquiv _ j (universalProjection j hj)).val
    hu (BandSpace.openSectionsIso (geometry E r) V).inv).symm.trans
      (congrArg (Chart.map (BandSpace.openSectionsIso (geometry E r) V).inv) he)

theorem universal_overlap_unit (j k : Fin r → E) (V : Opens (geometry E r).toMonoid)
    (hj : V ≤ universalOpen j) (hk : V ≤ universalOpen k) :
    IsUnit ((universalChart j V hj).val.val k) := (universal_overlap j k V hj hk).choose

theorem universal_rechart (j k : Fin r → E) (V : Opens (geometry E r).toMonoid)
    (hj : V ≤ universalOpen j) (hk : V ≤ universalOpen k) :
    (universalChart j V hj).val.normalize k (universal_overlap_unit j k V hj hk) = universalChart k V hk :=
  (universal_overlap j k V hj hk).choose_spec

theorem universal_change (j k i : Fin r → E) (V : Opens (geometry E r).toMonoid)
    (hj : V ≤ universalOpen j) (hk : V ≤ universalOpen k) :
    (universalChart j V hj).val.val i =
      (universalChart j V hj).val.val k * (universalChart k V hk).val.val i := by
  rw [← universal_rechart j k V hj hk]
  change _ = _ * ((↑(universal_overlap_unit j k V hj hk).unit⁻¹ :
    (geometry E r).enrichment.obj V) * (universalChart j V hj).val.val i)
  rw [← mul_assoc, (universal_overlap_unit j k V hj hk).mul_val_inv, one_mul]

def universalCocycle (E : Type u) [Finite E] (r : ℕ) : Cocycle (geometry E r).enrichment.sheaf (fun j : (Fin r → E) => universalOpen j) where
  transition j k V hj hk := (universal_overlap_unit j k V hj hk).unit
  transition_restrict j k {V W} h hj hk := by
    apply Units.ext
    change (geometry E r).enrichment.presheaf.map (homOfLE h).op ((universalChart j W hj).val.val k) =
      (universalChart j V (h.trans hj)).val.val k
    exact congrArg (fun q : Chart j ((geometry E r).enrichment.obj V) => q.val.val k) (universalChart_restrict j h hj)
  identity j V h := by
    apply Units.ext
    exact (universalChart j V h).property
  cocycle j k l V hj hk hl := by
    apply Units.ext
    exact (universal_change j k l V hj hk).symm

def universalLine (E : Type u) [Finite E] (r : ℕ) : Line (geometry E r).enrichment.sheaf := (universalCocycle E r).line universalOpen_cover

def universalSection (i : Fin r → E) : (universalLine E r).Sections ⊤ :=
  ⟨fun j => (universalChart j (⊤ ⊓ universalOpen j) inf_le_right).val.val i, by
    intro j k V hV hj hk
    have h1 := congrArg (fun q : Chart j ((geometry E r).enrichment.obj V) => q.val.val i)
      (universalChart_restrict j (le_inf hV hj) inf_le_right)
    have h2 := congrArg (fun q : Chart k ((geometry E r).enrichment.obj V) => q.val.val i)
      (universalChart_restrict k (le_inf hV hk) inf_le_right)
    exact h1.trans ((universal_change j k i V hj hk).trans
      (congrArg (fun a : (geometry E r).enrichment.obj V => (universalChart j V hj).val.val k * a) h2.symm))⟩

theorem universalSection_coefficient (j i : Fin r → E) (V : Opens (geometry E r).toMonoid)
    (h : V ≤ universalOpen j) :
    (((universalCocycle E r).frame j).equiv V h).symm
      ((universalLine E r).action.restrict (show V ≤ ⊤ from le_top) (universalSection i)) =
        (universalChart j V h).val.val i := by
  change Cocycle.res (O := (geometry E r).enrichment.sheaf) _ (Cocycle.res (O := (geometry E r).enrichment.sheaf) _ ((universalChart j (⊤ ⊓ universalOpen j) inf_le_right).val.val i)) = _
  rw [Cocycle.res_res]
  exact congrArg (fun q : Chart j ((geometry E r).enrichment.obj V) => q.val.val i)
    (universalChart_restrict j (le_inf le_top h) inf_le_right)

theorem universalSection_generates : (universalLine E r).Generates universalSection := by
  intro x
  obtain ⟨j, hj⟩ := universalOpen_cover x
  refine ⟨j, universalOpen j, le_top, hj, (universalCocycle E r).frame j, ?_⟩
  apply (((universalCocycle E r).frame j).equiv (universalOpen j) le_rfl).symm.injective
  erw [Equiv.symm_apply_apply, universalSection_coefficient]
  exact (universalChart j (universalOpen j) le_rfl).property.symm


theorem universalSection_laws : SectionLaws (universalLine E r) universalSection := by
  apply (frame_laws_iff universalOpen universalOpen_cover (universalCocycle E r).frame _).mpr
  intro j
  refine ⟨(universalChart j (universalOpen j) le_rfl).val,?_⟩
  funext i
  exact (universalSection_coefficient j i (universalOpen j) le_rfl).symm

def universalFamily (E : Type u) [Finite E] (r : ℕ) :
    Family E r (geometry E r).enrichment.sheaf where
  line := universalLine E r
  sections := universalSection
  generates := universalSection_generates
  laws := universalSection_laws

end Applications.Matroid.PluckerBand
