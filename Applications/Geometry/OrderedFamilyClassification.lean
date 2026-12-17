import Applications.Geometry.OrderedFamilyRecovery

/-! # Representability of the ordered family functor -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace Applications.Matroid.PluckerBand
variable {E : Type u} {r : ℕ}

section Empty
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} [IsEmpty X]

def emptyFamily (L : Line O) (s : (Fin r → E) → L.Sections ⊤) : Family E r O where
  line := L
  sections := s
  generates x := isEmptyElim x
  laws := by
    let U : PEmpty.{u+1} → Opens X := fun j => isEmptyElim j
    apply (frame_laws_iff U (fun x => isEmptyElim x) (fun j => isEmptyElim j) s).mpr
    exact fun j => isEmptyElim j

namespace Family
def emptyHom (A B : Family E r O) : A ⟶ B where
  linear := Line.zeroHom A.line B.line
  section_eq _ := (B.line.action.sections_subsingleton_of_isEmpty ⊤).elim _ _
def emptyIso (A B : Family E r O) : A ≅ B := asIso (emptyHom A B)
end Family

theorem classes_subsingleton_of_isEmpty : Subsingleton (IsomorphismClass E r O) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b ?_⟩
  intro A B
  exact Quotient.sound ⟨A.emptyIso B⟩

abbrev emptyClassification (E : Type u) (r : ℕ) (O : TopCat.Sheaf BandCat.{u} X) : Unique (IsomorphismClass E r O) where
  default := Quotient.mk _ (emptyFamily (Line.free O) (fun _ => (Line.free O).action.zero ⊤))
  uniq _ := classes_subsingleton_of_isEmpty.elim _ _
end Empty

def familyClasses (E : Type u) (r : ℕ) : BandSpace.Scheme.{u}ᵒᵖ ⥤ Type (u + 1) where
  obj S := IsomorphismClass E r S.unop.space.enrichment.sheaf
  map f := TypeCat.ofHom (pullbackClasses (ScalarMap.ofSpaceMap f.unop))
  map_id S := by
    ext q
    refine Quotient.inductionOn q ?_
    intro A
    exact Quotient.sound ⟨A.pullbackIdentity⟩
  map_comp f g := by
    ext q
    refine Quotient.inductionOn q ?_
    intro A
    exact Quotient.sound ⟨(A.pullbackComposition (ScalarMap.ofSpaceMap f.unop)
      (ScalarMap.ofSpaceMap g.unop)).symm⟩

variable [Finite E]
section
variable {S : BandSpace.Scheme.{u}} (g : S.space ⟶ geometry E r)
def pullUniversalOpen (j : Fin r → E) : Opens S.space.toMonoid :=
  (ScalarMap.ofSpaceMap g).pre (universalOpen j)
def pullUniversalImage (j : Fin r → E) :
    BandSpace.openRestrict S.space (pullUniversalOpen g j) ⟶
      BandSpace.openRestrict (geometry E r) (universalOpen j) :=
  BandSpace.liftOpen (BandSpace.openInclusion (geometry E r) (universalOpen j))
    (BandSpace.openInclusion S.space (pullUniversalOpen g j) ≫ g) (by
      rintro _ ⟨x, rfl⟩
      exact ⟨⟨g.hom.hom.base x.val, x.property⟩, rfl⟩)
theorem pullUniversalImage_fac (j : Fin r → E) :
    BandSpace.openInclusion S.space (pullUniversalOpen g j) ≫ g =
      pullUniversalImage g j ≫ BandSpace.openInclusion (geometry E r) (universalOpen j) :=
  (BandSpace.liftOpen_fac _ _ _).symm

def pullUniversalFrame (j : Fin r → E) :
    Frame ((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).line.action (pullUniversalOpen g j) :=
  (universalCocycle E r).pullbackFrame (ScalarMap.ofSpaceMap g) universalOpen_cover j

theorem pullUniversalFrame_one (j : Fin r → E) :
    (pullUniversalFrame g j).equiv (pullUniversalOpen g j) le_rfl 1 =
      ((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).line.action.restrict le_top
        (((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).sections j) := by
  apply ((pullUniversalFrame g j).equiv (pullUniversalOpen g j) le_rfl).symm.injective
  rw [Equiv.symm_apply_apply]
  have he := (universalCocycle E r).pullbackFrame_global_section (ScalarMap.ofSpaceMap g)
    universalOpen_cover j (universalSection j) (pullUniversalOpen g j) le_rfl
  change _ = (ScalarMap.ofSpaceMap g).app le_rfl
    ((((universalCocycle E r).frame j).equiv (universalOpen j) le_rfl).symm
      ((universalLine E r).action.restrict le_top (universalSection j))) at he
  rw [universalSection_coefficient, (universalChart j (universalOpen j) le_rfl).property,
    map_one] at he
  exact he.symm

theorem pullUniversalOpen_le_frameLocus (j : Fin r → E) :
    pullUniversalOpen g j ≤ ((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).chartOpen j := by
  apply (((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).line.le_frameLocus_iff _ _).mpr
  exact ⟨pullUniversalFrame g j, pullUniversalFrame_one g j⟩

theorem pullback_classifier :
    ((universalFamily E r).pullback (ScalarMap.ofSpaceMap g)).classifier (S := S) = g := by
  let B := (universalFamily E r).pullback (ScalarMap.ofSpaceMap g)
  have cover : iSup (pullUniversalOpen g) = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨j, hj⟩ := universalOpen_cover (g.hom.hom.base x)
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  apply BandSpace.openCover_hom_ext (pullUniversalOpen g) cover
  intro j
  let hU := pullUniversalOpen_le_frameLocus g j
  have hc : BandSpace.openRestrictionMap S.space hU ≫ B.classifierChart (S := S) j =
      pullUniversalImage g j ≫ universalProjection j le_rfl := by
    apply BandAffineMaps.band_hom_ext
    apply (chartHomEquiv j).injective
    apply Subtype.ext
    apply Point.ext
    intro i
    change BandAffineMaps.bandGlobalPull (BandSpace.openRestrictionMap S.space hU ≫
      B.classifierChart (S := S) j) (chartCoordinate j i) =
      BandAffineMaps.bandGlobalPull (pullUniversalImage g j ≫ universalProjection j le_rfl) (chartCoordinate j i)
    rw [B.classifierChart_restrict_coordinate]
    have he := universal_pull_section_coordinate g j i le_rfl
      (pullUniversalImage g j) (pullUniversalImage_fac g j)
    refine Eq.trans ?_ he
    have ht := B.chartTuple_in_frame j i hU (pullUniversalFrame g j) (pullUniversalFrame_one g j)
    change S.space.enrichment.presheaf.map _ (B.chartTuple j i) =
      (BandSpace.openSectionsIso S.space (pullUniversalOpen g j)).hom
        (((pullUniversalFrame g j).equiv (pullUniversalOpen g j) le_rfl).symm
          (B.line.action.restrict le_top (B.sections i)))
    rw [← ht]
    change S.space.enrichment.presheaf.map _ (B.chartTuple j i) =
      (S.space.enrichment.presheaf.map _ ≫ S.space.enrichment.presheaf.map _) (B.chartTuple j i)
    rw [← S.space.enrichment.presheaf.map_comp]
    rfl
  calc
    _ = BandSpace.openRestrictionMap S.space hU ≫
        (BandSpace.openInclusion S.space (B.chartOpen j) ≫ B.classifier (S := S)) := by
      rw [← Category.assoc, BandSpace.openRestrictionMap_fac]
    _ = BandSpace.openRestrictionMap S.space hU ≫ (B.classifierChart (S := S) j ≫ geometryChart j) := by
      rw [B.classifier_chart]
    _ = (pullUniversalImage g j ≫ universalProjection j le_rfl) ≫ geometryChart j := by
      rw [← Category.assoc, hc]
    _ = _ := by rw [Category.assoc, universalProjection_fac, ← pullUniversalImage_fac]
end

def classificationEquiv (E : Type u) [Finite E] (r : ℕ) (S : BandSpace.Scheme.{u}) :
    IsomorphismClass E r S.space.enrichment.sheaf ≃ (S.space ⟶ geometry E r) where
  toFun := classifyingMap E r S
  invFun g := Quotient.mk _ ((universalFamily E r).pullback (ScalarMap.ofSpaceMap g))
  left_inv := by
    intro q
    refine Quotient.inductionOn q ?_
    intro A
    exact Quotient.sound ⟨(A.universalRecoveryIso (S := S)).symm⟩
  right_inv g := pullback_classifier g

namespace Family
variable {S T : BandSpace.Scheme.{u}} (A : Family E r T.space.enrichment.sheaf) (f : S.space ⟶ T.space)
theorem classifier_naturality :
    (A.pullback (ScalarMap.ofSpaceMap f)).classifier (S := S) = f ≫ A.classifier (S := T) := by
  let e := ((pullbackFunctor (ScalarMap.ofSpaceMap f)).mapIso (A.universalRecoveryIso (S := T))) ≪≫
    (universalFamily E r).pullbackComposition (ScalarMap.ofSpaceMap (A.classifier (S := T))) (ScalarMap.ofSpaceMap f)
  have h := e.hom.classifier_eq (S := S)
  change (A.pullback (ScalarMap.ofSpaceMap f)).classifier (S := S) =
    ((universalFamily E r).pullback (ScalarMap.ofSpaceMap (f ≫ A.classifier (S := T)))).classifier (S := S) at h
  exact h.trans (pullback_classifier (f ≫ A.classifier (S := T)))
end Family

variable {S T : BandSpace.Scheme.{u}} (f : S.space ⟶ T.space)
theorem classificationEquiv_naturality (q : IsomorphismClass E r T.space.enrichment.sheaf) :
    classificationEquiv E r S (pullbackClasses (ScalarMap.ofSpaceMap f) q) = f ≫ classificationEquiv E r T q := by
  refine Quotient.inductionOn q ?_
  intro A
  exact A.classifier_naturality f

theorem universal_classifier (E : Type u) [Finite E] (r : ℕ) :
    (universalFamily E r).classifier (S := geometryScheme E r) = 𝟙 (geometry E r) :=
  ((universalFamily E r).pullbackIdentity.hom.classifier_eq (S := geometryScheme E r)).symm.trans
    (pullback_classifier (S := geometryScheme E r) (𝟙 (geometry E r)))

def classificationNatIso (E : Type u) [Finite E] (r : ℕ) :
    familyClasses E r ≅ uliftYoneda.{u+1}.obj (geometryScheme E r) :=
  NatIso.ofComponents (fun S => ((classificationEquiv E r S.unop).trans Equiv.ulift.symm).toIso)
    (by
      intro S T f
      ext q
      exact congrArg ULift.up (classificationEquiv_naturality f.unop q))

/-- The empty tuple is a global frame in rank zero. There is one class
even when the ground or the base is empty. -/
abbrev rankZeroClassification (E : Type u) [Finite E] (S : BandSpace.Scheme.{u}) :
    Unique (IsomorphismClass E 0 S.space.enrichment.sheaf) := by
  let j : Fin 0 → E := Fin.elim0
  letI := emptyTuple (B := S.space.enrichment.obj ⊤) j
  refine ⟨⟨Quotient.mk _ (Chart.freeFamily (O := S.space.enrichment.sheaf)
    (default : Chart j (S.space.enrichment.obj ⊤)))⟩,?_⟩
  intro q
  apply (classificationEquiv E 0 S).injective
  apply (cancel_mono (rankZeroIso j).inv).mp
  apply (affineTargetChartEquiv S.locallyAffine j).injective
  exact Subsingleton.elim _ _

theorem Family.empty_of_overrank (A : Family E r S.space.enrichment.sheaf)
    (h : Nat.card E < r) : IsEmpty S.space.toMonoid :=
  ⟨fun x => (overrank h).false ((A.classifier (S := S)).hom.hom.base x)⟩

end Applications.Matroid.PluckerBand
