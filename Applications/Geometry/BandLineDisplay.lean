import Applications.Geometry.BandLinePullback
import Mathlib.CategoryTheory.Products.Basic

/-! # Line descent through native open restrictions and fixed-site displays

The comparison retains compatible scalar-linear maps. Tensor, geometric
pullback and refinement use the native constructions and their proved recovery.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TopologicalSpace Opposite BandScalarSheaf BandLine
universe u
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def nativeLineData (d : LineData O U) : NativeOpenActionData.LineData O U :=
  ⟨d.obj.toNative, d.property⟩
def nativeLineDataFunctor : LineData O U ⥤ NativeOpenActionData.LineData O U where
  obj := nativeLineData
  map a := ObjectProperty.homMk (toNativeFunctor.map a.hom)
  map_id d := by apply ObjectProperty.hom_ext; exact toNativeFunctor.map_id d.obj
  map_comp a b := by apply ObjectProperty.hom_ext; exact toNativeFunctor.map_comp a.hom b.hom
def nativeLineDataFullyFaithful : (nativeLineDataFunctor (O := O) (U := U)).FullyFaithful where
  preimage a := ObjectProperty.homMk (Hom.ofNative a.hom)
  map_preimage {d e} a := by
    apply ObjectProperty.hom_ext
    exact (homNativeEquiv d.obj e.obj).apply_symm_apply a.hom
  preimage_map {d e} a := by
    apply ObjectProperty.hom_ext
    exact (homNativeEquiv d.obj e.obj).symm_apply_apply a.hom
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def displayLineData (d : LineData O U) : DisplayOpenActionData.LineData O U :=
  ⟨d.obj.toDisplay, fun i =>
    (nativeDisplayLine O (U i) (d.obj.localLine d.property i)).property⟩
def displayLineDataRecovery (d : LineData O U) :
    DisplayOpenActionData.nativeLineData (displayLineData d) ≅ d :=
  ObjectProperty.isoMk _ d.obj.displayRecovery
def displayLineDataMap {d e : LineData O U} (a : d ⟶ e) : displayLineData d ⟶ displayLineData e :=
  ObjectProperty.homMk (DisplayOpenActionData.Hom.ofNative
    (d.obj.displayRecovery.hom ≫ a.hom ≫ e.obj.displayRecovery.inv))
theorem displayLineDataMap_native {d e : LineData O U} (a : d ⟶ e) :
    DisplayOpenActionData.nativeLineDataFunctor.map (displayLineDataMap a) =
      (displayLineDataRecovery d).hom ≫ a ≫ (displayLineDataRecovery e).inv := by
  apply ObjectProperty.hom_ext
  exact (DisplayOpenActionData.homNativeEquiv _ _).apply_symm_apply _
def displayLineDataFunctor : LineData O U ⥤ DisplayOpenActionData.LineData O U where
  obj := displayLineData
  map := displayLineDataMap
  map_id d := by
    apply DisplayOpenActionData.nativeLineDataFullyFaithful.map_injective
    rw [displayLineDataMap_native, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]
    rfl
  map_comp a b := by
    apply DisplayOpenActionData.nativeLineDataFullyFaithful.map_injective
    rw [Functor.map_comp, displayLineDataMap_native, displayLineDataMap_native, displayLineDataMap_native]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def tensorLineData (cover : ∀ x : X, ∃ i, x ∈ U i) (d e : LineData O U) : LineData O U :=
  NativeOpenActionData.displayLineData
    (NativeOpenActionData.tensorLineData cover (nativeLineData d) (nativeLineData e))
def fixedSiteTensor (cover : ∀ x : X, ∃ i, x ∈ U i) (d e : LineData O U) :
    ((fixedSiteLineFunctor cover).obj d).tensor ((fixedSiteLineFunctor cover).obj e) ≅
      (fixedSiteLineFunctor cover).obj (tensorLineData cover d e) :=
  ((fixedSiteLineFunctor cover).obj d).tensorIso ((fixedSiteLineFunctor cover).obj e)
    (d.obj.fixedSiteLineIso cover d.property) (e.obj.fixedSiteLineIso cover e.property) ≪≫
    NativeOpenActionData.tensorDescentIso cover (nativeLineData d) (nativeLineData e) ≪≫
    ((NativeOpenActionData.lineDescentFunctor cover).mapIso
      (NativeOpenActionData.displayLineDataRecovery
        (NativeOpenActionData.tensorLineData cover (nativeLineData d) (nativeLineData e)))).symm ≪≫
    ((tensorLineData cover d e).obj.fixedSiteLineIso cover (tensorLineData cover d e).property).symm
theorem fixedSiteTensor_recovery (cover : ∀ x : X, ∃ i, x ∈ U i) (d e : LineData O U) :
    (fixedSiteTensor cover d e).hom ≫
      ((tensorLineData cover d e).obj.fixedSiteLineIso cover (tensorLineData cover d e).property).hom ≫
      ((NativeOpenActionData.lineDescentFunctor cover).mapIso
        (NativeOpenActionData.displayLineDataRecovery
          (NativeOpenActionData.tensorLineData cover (nativeLineData d) (nativeLineData e)))).hom =
    ((fixedSiteLineFunctor cover).obj d).tensorMap ((fixedSiteLineFunctor cover).obj e)
      (d.obj.fixedSiteLineIso cover d.property).hom (e.obj.fixedSiteLineIso cover e.property).hom ≫
      (NativeOpenActionData.tensorDescentIso cover (nativeLineData d) (nativeLineData e)).hom := by
  simp only [fixedSiteTensor, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rfl
def tensorLineDataMap (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    tensorLineData cover d e ⟶ tensorLineData cover d' e' :=
  NativeOpenActionData.displayLineDataMap
    (NativeOpenActionData.tensorLineDataMap cover (nativeLineDataFunctor.map a) (nativeLineDataFunctor.map b))

theorem nativeLineData_descent (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e : LineData O U} (a : d ⟶ e) :
    (NativeOpenActionData.lineDescentFunctor cover).map (nativeLineDataFunctor.map a) =
      (lineDescentFunctor cover).map a := rfl

def tensorDescentIso (cover : ∀ x : X, ∃ i, x ∈ U i) (d e : LineData O U) :
    ((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e) ≅
      (lineDescentFunctor cover).obj (tensorLineData cover d e) :=
  NativeOpenActionData.tensorDescentIso cover (nativeLineData d) (nativeLineData e) ≪≫
    ((NativeOpenActionData.lineDescentFunctor cover).mapIso
      (NativeOpenActionData.displayLineDataRecovery
        (NativeOpenActionData.tensorLineData cover (nativeLineData d) (nativeLineData e)))).symm

theorem tensorLineDataMap_descent (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    (lineDescentFunctor cover).map (tensorLineDataMap cover a b) =
      (tensorDescentIso cover d e).inv ≫
        ((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
          ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b) ≫
        (tensorDescentIso cover d' e').hom := by
  rw [← nativeLineData_descent]
  change (NativeOpenActionData.lineDescentFunctor cover).map
    (nativeLineDataFunctor.map (NativeOpenActionData.displayLineDataMap _)) = _
  rw [NativeOpenActionData.displayLineDataMap_native, Functor.map_comp, Functor.map_comp,
    NativeOpenActionData.tensorLineDataMap_descent, nativeLineData_descent, nativeLineData_descent]
  simp only [tensorDescentIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Category.assoc]
  rfl
theorem fixedSiteTensor_as_descent (cover : ∀ x : X, ∃ i, x ∈ U i) (d e : LineData O U) :
    (fixedSiteTensor cover d e).hom =
      ((fixedSiteLineFunctor cover).obj d).tensorMap ((fixedSiteLineFunctor cover).obj e)
        ((fixedSiteLineNatIso cover).hom.app d) ((fixedSiteLineNatIso cover).hom.app e) ≫
      (tensorDescentIso cover d e).hom ≫
        (fixedSiteLineNatIso cover).inv.app (tensorLineData cover d e) := by
  simp only [fixedSiteTensor, tensorDescentIso, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rfl

theorem tensorDescentIso_naturality (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    ((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
      ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b) ≫
        (tensorDescentIso cover d' e').hom =
      (tensorDescentIso cover d e).hom ≫ (lineDescentFunctor cover).map (tensorLineDataMap cover a b) := by
  rw [tensorLineDataMap_descent, Iso.hom_inv_id_assoc]

theorem fixedSiteTensor_naturality (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    ((fixedSiteLineFunctor cover).obj d).tensorMap ((fixedSiteLineFunctor cover).obj e)
      ((fixedSiteLineFunctor cover).map a) ((fixedSiteLineFunctor cover).map b) ≫
        (fixedSiteTensor cover d' e').hom =
      (fixedSiteTensor cover d e).hom ≫ (fixedSiteLineFunctor cover).map (tensorLineDataMap cover a b) := by
  let η := fixedSiteLineNatIso (O := O) cover
  have ht : ((fixedSiteLineFunctor cover).obj d).tensorMap ((fixedSiteLineFunctor cover).obj e)
      ((fixedSiteLineFunctor cover).map a) ((fixedSiteLineFunctor cover).map b) ≫
      ((fixedSiteLineFunctor cover).obj d').tensorMap ((fixedSiteLineFunctor cover).obj e')
        (η.hom.app d') (η.hom.app e') =
    ((fixedSiteLineFunctor cover).obj d).tensorMap ((fixedSiteLineFunctor cover).obj e)
      (η.hom.app d) (η.hom.app e) ≫
      ((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
        ((lineDescentFunctor cover).map a) ((lineDescentFunctor cover).map b) := by
    rw [← Line.tensorMap_comp, ← Line.tensorMap_comp, η.hom.naturality a, η.hom.naturality b]
  rw [fixedSiteTensor_as_descent, fixedSiteTensor_as_descent]
  change _ ≫ (_ ≫ _ ≫ η.inv.app _) = (_ ≫ _ ≫ η.inv.app _) ≫ _
  rw [← Category.assoc, ht]
  simp only [Category.assoc]
  have hn := congrArg (fun k => k ≫ η.inv.app (tensorLineData cover d' e'))
    (tensorDescentIso_naturality cover a b)
  simp only [Category.assoc] at hn
  rw [hn, η.inv.naturality]
theorem fixedSiteTensor_pair (cover : ∀ x : X, ∃ i, x ∈ U i) (d e : LineData O U)
    (W : Opens X) (x : ((fixedSiteLineFunctor cover).obj d).Sections W)
    (y : ((fixedSiteLineFunctor cover).obj e).Sections W) :
    ((NativeOpenActionData.lineDescentFunctor cover).mapIso
      (NativeOpenActionData.displayLineDataRecovery
        (NativeOpenActionData.tensorLineData cover (nativeLineData d) (nativeLineData e)))).hom.hom.app (op W)
      (((tensorLineData cover d e).obj.fixedSiteLineIso cover (tensorLineData cover d e).property).hom.hom.app (op W)
        ((fixedSiteTensor cover d e).hom.hom.app (op W)
          (((fixedSiteLineFunctor cover).obj d).tensorPair ((fixedSiteLineFunctor cover).obj e) W x y))) =
    (NativeOpenActionData.tensorDescentIso cover (nativeLineData d) (nativeLineData e)).hom.hom.app (op W)
      (((lineDescentFunctor cover).obj d).tensorPair ((lineDescentFunctor cover).obj e) W
        ((d.obj.fixedSiteLineIso cover d.property).hom.hom.app (op W) x)
        ((e.obj.fixedSiteLineIso cover e.property).hom.hom.app (op W) y)) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom (fixedSiteTensor_recovery cover d e)) (op W))
    (((fixedSiteLineFunctor cover).obj d).tensorPair ((fixedSiteLineFunctor cover).obj e) W x y)
  change _ = (NativeOpenActionData.tensorDescentIso cover (nativeLineData d) (nativeLineData e)).hom.hom.app (op W)
    ((((fixedSiteLineFunctor cover).obj d).tensorMap ((fixedSiteLineFunctor cover).obj e)
      (d.obj.fixedSiteLineIso cover d.property).hom (e.obj.fixedSiteLineIso cover e.property).hom).hom.app (op W) _) at h
  rw [Line.tensorMap_pair] at h
  exact h
theorem tensorLineDataMap_id (cover : ∀ x : X, ∃ i, x ∈ U i) (d e : LineData O U) :
    tensorLineDataMap cover (𝟙 d) (𝟙 e) = 𝟙 (tensorLineData cover d e) := by
  apply (lineDescentFullyFaithful cover).map_injective
  rw [tensorLineDataMap_descent, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Line.tensorMap_id,
    Category.id_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

theorem tensorLineDataMap_comp (cover : ∀ x : X, ∃ i, x ∈ U i)
    {d e d' e' d'' e'' : LineData O U}
    (a : d ⟶ d') (b : e ⟶ e') (a' : d' ⟶ d'') (b' : e' ⟶ e'') :
    tensorLineDataMap cover (a ≫ a') (b ≫ b') =
      tensorLineDataMap cover a b ≫ tensorLineDataMap cover a' b' := by
  apply (lineDescentFullyFaithful cover).map_injective
  simp only [tensorLineDataMap_descent, Functor.map_comp, Line.tensorMap_comp, Category.assoc,
    Iso.hom_inv_id_assoc]
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def displayLineDataNativeNatIso :
    displayLineDataFunctor ⋙ DisplayOpenActionData.nativeLineDataFunctor (O := O) (U := U) ≅ 𝟭 (LineData O U) :=
  NatIso.ofComponents displayLineDataRecovery (by
    intro d e a
    change DisplayOpenActionData.nativeLineDataFunctor.map (displayLineDataMap a) ≫
      (displayLineDataRecovery e).hom = (displayLineDataRecovery d).hom ≫ a
    rw [displayLineDataMap_native]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
def displayLineDataDescentNatIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    displayLineDataFunctor ⋙ DisplayOpenActionData.lineDescentFunctor (O := O) cover ≅
      lineDescentFunctor cover :=
  Functor.isoWhiskerRight displayLineDataNativeNatIso (lineDescentFunctor cover)
def displayLineDataFixedSiteNatIso (cover : ∀ x : X, ∃ i, x ∈ U i) :
    displayLineDataFunctor ⋙ DisplayOpenActionData.fixedSiteLineFunctor (O := O) cover ≅
      lineDescentFunctor cover :=
  Functor.isoWhiskerLeft displayLineDataFunctor (DisplayOpenActionData.fixedSiteLineNatIso cover) ≪≫
    displayLineDataDescentNatIso cover
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y}
def pullbackDataFunctor (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R) :
    LineData O U ⥤ LineData R (fun i => f.pre (U i)) :=
  nativeLineDataFunctor ⋙ NativeOpenActionData.pullbackDataFunctor cover f ⋙
    NativeOpenActionData.displayLineDataFunctor

def fixedSitePullbackNatIso (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R) :
    fixedSiteLineFunctor cover ⋙ Line.pullbackFunctor f ≅
      pullbackDataFunctor cover f ⋙ fixedSiteLineFunctor (NativeOpenActionData.pullback_cover cover f) :=
  Functor.isoWhiskerRight (fixedSiteLineNatIso cover) (Line.pullbackFunctor f) ≪≫
    Functor.isoWhiskerLeft nativeLineDataFunctor (NativeOpenActionData.pullbackDescentNatIso cover f) ≪≫
    Functor.isoWhiskerLeft (nativeLineDataFunctor ⋙ NativeOpenActionData.pullbackDataFunctor cover f)
      (NativeOpenActionData.displayLineDataFixedSiteNatIso (NativeOpenActionData.pullback_cover cover f)).symm
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ j, V j ≤ U (r j))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ j, x ∈ V j)
def refinementFunctor : LineData O U ⥤ LineData O V :=
  nativeLineDataFunctor ⋙ NativeOpenActionData.refinementFunctor V r hV cover coverV ⋙
    NativeOpenActionData.displayLineDataFunctor

def fixedSiteRefinementNatIso : fixedSiteLineFunctor (O := O) cover ≅
    refinementFunctor V r hV cover coverV ⋙ fixedSiteLineFunctor coverV :=
  fixedSiteLineNatIso cover ≪≫
    Functor.isoWhiskerLeft nativeLineDataFunctor
      (NativeOpenActionData.refinementDescentNatIso V r hV cover coverV) ≪≫
    Functor.isoWhiskerLeft
      (nativeLineDataFunctor ⋙ NativeOpenActionData.refinementFunctor V r hV cover coverV)
      (NativeOpenActionData.displayLineDataFixedSiteNatIso coverV).symm
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y}
theorem fixedSitePullback_recovery (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R)
    (d : LineData O U) :
    (fixedSitePullbackNatIso cover f).hom.app d ≫
      (NativeOpenActionData.displayLineDataFixedSiteNatIso
        (NativeOpenActionData.pullback_cover cover f)).hom.app
          (NativeOpenActionData.pullbackLineData cover f (nativeLineData d)) =
      ((fixedSiteLineFunctor cover).obj d).pullbackMap f ((fixedSiteLineNatIso cover).hom.app d) ≫
        (NativeOpenActionData.pullbackDescentIso cover f (nativeLineData d)).hom := by
  let E := (NativeOpenActionData.displayLineDataFixedSiteNatIso
    (NativeOpenActionData.pullback_cover cover f)).app
      (NativeOpenActionData.pullbackLineData cover f (nativeLineData d))
  change ((((fixedSiteLineFunctor cover).obj d).pullbackMap f
    ((fixedSiteLineNatIso cover).hom.app d)) ≫
      (NativeOpenActionData.pullbackDescentIso cover f (nativeLineData d)).hom ≫ E.inv) ≫ E.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem fixedSitePullback_section (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R)
    (d : LineData O U) (W : Opens Y) (s : ((fixedSiteLineFunctor cover).obj d).Sections W) :
    ((NativeOpenActionData.displayLineDataFixedSiteNatIso
        (NativeOpenActionData.pullback_cover cover f)).hom.app
          (NativeOpenActionData.pullbackLineData cover f (nativeLineData d))).hom.app (op (f.pre W))
      (((fixedSitePullbackNatIso cover f).hom.app d).hom.app (op (f.pre W))
        (((fixedSiteLineFunctor cover).obj d).pullbackSection f W s)) =
    (NativeOpenActionData.pullbackDescentIso cover f (nativeLineData d)).hom.hom.app (op (f.pre W))
      (((lineDescentFunctor cover).obj d).pullbackSection f W
        (((fixedSiteLineNatIso cover).hom.app d).hom.app (op W) s)) := by
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg Action.Hom.hom (fixedSitePullback_recovery cover f d)) (op (f.pre W)))
    (((fixedSiteLineFunctor cover).obj d).pullbackSection f W s)
  change _ = (NativeOpenActionData.pullbackDescentIso cover f (nativeLineData d)).hom.hom.app _
    ((((fixedSiteLineFunctor cover).obj d).pullbackMap f ((fixedSiteLineNatIso cover).hom.app d)).hom.app _ _) at h
  rw [Line.pullbackMap_section] at h
  exact h
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
def fixedSiteLineFullyFaithful (cover : ∀ x : X, ∃ i, x ∈ U i) :
    (fixedSiteLineFunctor (O := O) cover).FullyFaithful :=
  (fixedSiteLineEquivalence cover).fullyFaithfulFunctor
variable {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ j, V j ≤ U (r j))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ j, x ∈ V j)
def refinementLineData (d : LineData O U) : LineData O V :=
  NativeOpenActionData.displayLineData (NativeOpenActionData.refinementLineData V r hV cover (nativeLineData d))
theorem refinementFunctor_obj (d : LineData O U) :
    (refinementFunctor V r hV cover coverV).obj d = refinementLineData V r hV cover d := rfl
def fixedSiteRefinementIso (d : LineData O U) :
    (fixedSiteLineFunctor cover).obj d ≅ (fixedSiteLineFunctor coverV).obj (refinementLineData V r hV cover d) :=
  (fixedSiteRefinementNatIso V r hV cover coverV).app d

theorem fixedSiteRefinementIso_naturality {d e : LineData O U} (a : d ⟶ e) :
    (fixedSiteLineFunctor cover).map a ≫ (fixedSiteRefinementIso V r hV cover coverV e).hom =
      (fixedSiteRefinementIso V r hV cover coverV d).hom ≫
        (fixedSiteLineFunctor coverV).map ((refinementFunctor V r hV cover coverV).map a) :=
  (fixedSiteRefinementNatIso V r hV cover coverV).hom.naturality a
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
def refinementId : refinementFunctor (O := O) U id (fun i => le_refl (U i)) cover cover ≅ 𝟭 (LineData O U) :=
  ((fixedSiteLineFullyFaithful cover).whiskeringRight (LineData O U)).preimageIso
    (fixedSiteRefinementNatIso U id (fun i => le_refl (U i)) cover cover).symm
variable {κ τ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (coverV : ∀ x : X, ∃ a, x ∈ V a) (W : τ → Opens X) (s : τ → κ)
    (hW : ∀ b, W b ≤ V (s b)) (coverW : ∀ x : X, ∃ b, x ∈ W b)
def refinementComp : refinementFunctor (O := O) V r hV cover coverV ⋙
    refinementFunctor W s hW coverV coverW ≅
      refinementFunctor W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW :=
  ((fixedSiteLineFullyFaithful coverW).whiskeringRight (LineData O U)).preimageIso
    (Functor.isoWhiskerLeft (refinementFunctor V r hV cover coverV)
      (fixedSiteRefinementNatIso W s hW coverV coverW).symm ≪≫
    (fixedSiteRefinementNatIso V r hV cover coverV).symm ≪≫
    fixedSiteRefinementNatIso W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
theorem refinementId_descent (d : LineData O U) :
    (fixedSiteLineFunctor cover).map ((refinementId cover).hom.app d) =
      (fixedSiteRefinementIso U id (fun i => le_refl (U i)) cover cover d).inv :=
  congrArg (fun a : refinementFunctor U id (fun i => le_refl (U i)) cover cover ⋙
      fixedSiteLineFunctor cover ⟶ fixedSiteLineFunctor cover => a.app d)
    (((fixedSiteLineFullyFaithful (O := O) cover).whiskeringRight (LineData O U)).map_preimage
      (X := refinementFunctor U id (fun i => le_refl (U i)) cover cover)
      (Y := 𝟭 (LineData O U))
      (fixedSiteRefinementNatIso U id (fun i => le_refl (U i)) cover cover).inv)
variable {κ τ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (coverV : ∀ x : X, ∃ a, x ∈ V a) (W : τ → Opens X) (s : τ → κ)
    (hW : ∀ b, W b ≤ V (s b)) (coverW : ∀ x : X, ∃ b, x ∈ W b)
theorem refinementComp_descent (d : LineData O U) :
    (fixedSiteLineFunctor coverW).map ((refinementComp cover V r hV coverV W s hW coverW).hom.app d) =
    (fixedSiteRefinementIso W s hW coverV coverW (refinementLineData V r hV cover d)).inv ≫
      (fixedSiteRefinementIso V r hV cover coverV d).inv ≫
      (fixedSiteRefinementIso W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW d).hom :=
  congrArg (fun a : (refinementFunctor V r hV cover coverV ⋙ refinementFunctor W s hW coverV coverW) ⋙
      fixedSiteLineFunctor coverW ⟶
      refinementFunctor W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW ⋙
      fixedSiteLineFunctor coverW => a.app d)
    (((fixedSiteLineFullyFaithful (O := O) coverW).whiskeringRight (LineData O U)).map_preimage
      (X := refinementFunctor V r hV cover coverV ⋙ refinementFunctor W s hW coverV coverW)
      (Y := refinementFunctor W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW)
      (Functor.isoWhiskerLeft (refinementFunctor V r hV cover coverV)
          (fixedSiteRefinementNatIso W s hW coverV coverW).symm ≪≫
        (fixedSiteRefinementNatIso V r hV cover coverV).symm ≪≫
        fixedSiteRefinementNatIso W (r ∘ s) (fun b => (hW b).trans (hV (s b))) cover coverW).hom)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementMap_descent {d e : LineData O U} (a : d ⟶ e) :
    (fixedSiteLineFunctor coverV).map ((refinementFunctor V r hV cover coverV).map a) =
    (fixedSiteRefinementIso V r hV cover coverV d).inv ≫
      (fixedSiteLineFunctor cover).map a ≫ (fixedSiteRefinementIso V r hV cover coverV e).hom := by
  rw [fixedSiteRefinementIso_naturality, Iso.inv_hom_id_assoc]
theorem refinement_left_identity (d : LineData O U) :
    (refinementFunctor V r hV cover coverV).map ((refinementId cover).hom.app d) =
      (refinementComp cover U id (fun i => le_refl (U i)) cover V r hV coverV).hom.app d := by
  apply (fixedSiteLineFullyFaithful coverV).map_injective
  rw [refinementMap_descent, refinementId_descent, refinementComp_descent]
  rfl
theorem refinement_right_identity (d : LineData O U) :
    (refinementId coverV).hom.app (refinementLineData V r hV cover d) =
      (refinementComp cover V r hV coverV V id (fun j => le_refl (V j)) coverV).hom.app d := by
  apply (fixedSiteLineFullyFaithful coverV).map_injective
  rw [refinementId_descent, refinementComp_descent]
  change (fixedSiteRefinementIso V id (fun j => le_refl (V j)) coverV coverV
      (refinementLineData V r hV cover d)).inv =
    (fixedSiteRefinementIso V id (fun j => le_refl (V j)) coverV coverV
      (refinementLineData V r hV cover d)).inv ≫
    (fixedSiteRefinementIso V r hV cover coverV d).inv ≫
    (fixedSiteRefinementIso V r hV cover coverV d).hom
  rw [Iso.inv_hom_id, Category.comp_id]
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
    {κ τ σ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (coverV : ∀ x : X, ∃ a, x ∈ V a) (W : τ → Opens X) (s : τ → κ)
    (hW : ∀ b, W b ≤ V (s b)) (coverW : ∀ x : X, ∃ b, x ∈ W b)
    (T : σ → Opens X) (t : σ → τ) (hT : ∀ c, T c ≤ W (t c))
    (coverT : ∀ x : X, ∃ c, x ∈ T c)
theorem refinement_associativity (d : LineData O U) :
    (refinementFunctor T t hT coverW coverT).map
      ((refinementComp cover V r hV coverV W s hW coverW).hom.app d) ≫
      (refinementComp cover W (r ∘ s) (fun b => (hW b).trans (hV (s b))) coverW
        T t hT coverT).hom.app d =
    (refinementComp coverV W s hW coverW T t hT coverT).hom.app (refinementLineData V r hV cover d) ≫
      (refinementComp cover V r hV coverV T (s ∘ t) (fun c => (hT c).trans (hW (t c))) coverT).hom.app d := by
  apply (fixedSiteLineFullyFaithful coverT).map_injective
  simp only [Functor.map_comp, refinementMap_descent, refinementComp_descent, Category.assoc]
  simp only [Functor.comp_obj, refinementFunctor_obj]
  simp only [Iso.hom_inv_id_assoc]
  rfl
end BandScalarSheaf.DisplayOpenActionData
open BandScalarSheaf.NativeOpenActionData (pullback_cover)

namespace BandLine.Line
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z}
theorem pullUnit_composition_postcomp (f : ScalarMap O R) (g : ScalarMap R S)
    (L : Line O) (N : Line R) {P : Action.{u,u,u} S}
    (k : L.pullback f ⟶ N) (q : (N.pullback g).action ⟶ P) :
    ((L.pullUnit f).postcomp k).comp ((N.pullUnit g).postcomp q) =
    (((L.pullUnit f).comp ((L.pullback f).pullUnit g)).postcomp ((L.pullback f).pullbackMap g k)).postcomp q := by
  apply Semilinear.ext
  intro W s
  exact congrArg (q.hom.app (op (g.pre (f.pre W))))
    ((L.pullback f).pullbackMap_section g k (f.pre W) (L.pullbackSection f W s)).symm
end BandLine.Line
namespace BandScalarSheaf.Semilinear
theorem postcomp_three_comparison {X Y : TopCat.{u}}
    {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {f : ScalarMap O R} {L : Action.{u,u,u} O} {A B C D E : Action.{u,u,u} R}
    (v : Semilinear f L A) (w : Semilinear f L E)
    (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : A ⟶ E) (e : E ⟶ D)
    (h : a ≫ b ≫ c = d ≫ e) (hw : v.postcomp d = w) :
    ((v.postcomp a).postcomp b).postcomp c = w.postcomp e := by
  have hv : ((v.postcomp a).postcomp b).postcomp c = (v.postcomp d).postcomp e :=
    congrArg (fun m : A ⟶ D => v.postcomp m) h
  exact hv.trans (congrArg (fun m => m.postcomp e) hw)
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {f : ScalarMap O R} {L : Action.{u,u,u} O} {M N : Action.{u,u,u} R}
theorem DeterminesMaps.postcomp_iso {v : Semilinear f L M} (hv : v.DeterminesMaps) (e : M ≅ N) :
    (v.postcomp e.hom).DeterminesMaps := by
  intro P a b h
  apply (cancel_epi e.hom).mp
  exact hv h
end BandScalarSheaf.Semilinear
namespace BandScalarSheaf.DisplayOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y}
def pullbackLineData (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R) (d : LineData O U) :
    LineData R (fun i => f.pre (U i)) := (pullbackDataFunctor cover f).obj d

def fixedSitePullbackIso (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R) (d : LineData O U) :
    ((fixedSiteLineFunctor cover).obj d).pullback f ≅
      (fixedSiteLineFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d) :=
  (fixedSitePullbackNatIso cover f).app d
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
/-- The identity base map induces identity on displayed line data, up to the derived comparison. -/
def pullbackDataId : pullbackDataFunctor cover (ScalarMap.id O) ≅ 𝟭 (LineData O U) :=
  ((fixedSiteLineFullyFaithful cover).whiskeringRight (LineData O U)).preimageIso
    ((fixedSitePullbackNatIso cover (ScalarMap.id O)).symm ≪≫
      Functor.isoWhiskerLeft (fixedSiteLineFunctor cover) Line.pullbackIdNatIso)
theorem pullbackDataId_descent (d : LineData O U) :
    (fixedSiteLineFunctor cover).map ((pullbackDataId cover).hom.app d) =
      (fixedSitePullbackIso cover (ScalarMap.id O) d).inv ≫
        ((fixedSiteLineFunctor cover).obj d).pullbackId.hom :=
  congrArg (fun a : pullbackDataFunctor cover (ScalarMap.id O) ⋙ fixedSiteLineFunctor cover ⟶
    fixedSiteLineFunctor cover => a.app d)
    (((fixedSiteLineFullyFaithful (O := O) cover).whiskeringRight (LineData O U)).map_preimage
      (X := pullbackDataFunctor cover (ScalarMap.id O)) (Y := 𝟭 (LineData O U))
      (((fixedSitePullbackNatIso cover (ScalarMap.id O)).symm ≪≫
        Functor.isoWhiskerLeft (fixedSiteLineFunctor cover) Line.pullbackIdNatIso).hom))
theorem pullbackDataId_coherence (d : LineData O U) :
    (fixedSitePullbackIso cover (ScalarMap.id O) d).hom ≫
      (fixedSiteLineFunctor cover).map ((pullbackDataId cover).hom.app d) =
    ((fixedSiteLineFunctor cover).obj d).pullbackId.hom := by
  rw [pullbackDataId_descent, Iso.hom_inv_id_assoc]
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (g : ScalarMap R S)
/-- Composite scalar pullback agrees with successive displayed local pullbacks. -/
def pullbackDataComp :
    pullbackDataFunctor cover f ⋙ pullbackDataFunctor (pullback_cover cover f) g ≅
      pullbackDataFunctor cover (f.comp g) :=
  ((fixedSiteLineFullyFaithful (pullback_cover (pullback_cover cover f) g)).whiskeringRight
    (LineData O U)).preimageIso
    (Functor.isoWhiskerLeft (pullbackDataFunctor cover f)
        (fixedSitePullbackNatIso (pullback_cover cover f) g).symm ≪≫
      Functor.isoWhiskerRight (fixedSitePullbackNatIso cover f).symm (Line.pullbackFunctor g) ≪≫
      Functor.isoWhiskerLeft (fixedSiteLineFunctor cover) (Line.pullbackCompNatIso f g) ≪≫
      fixedSitePullbackNatIso cover (f.comp g))
theorem pullbackDataComp_descent (d : LineData O U) :
    (fixedSiteLineFunctor (pullback_cover (pullback_cover cover f) g)).map ((pullbackDataComp cover f g).hom.app d) =
    (fixedSitePullbackIso (pullback_cover cover f) g (pullbackLineData cover f d)).inv ≫
      (Line.pullbackFunctor g).map (fixedSitePullbackIso cover f d).inv ≫
      (((fixedSiteLineFunctor cover).obj d).pullbackComp f g).hom ≫
      (fixedSitePullbackIso cover (f.comp g) d).hom := by
  exact congrArg (fun a : (pullbackDataFunctor cover f ⋙ pullbackDataFunctor (pullback_cover cover f) g) ⋙
      fixedSiteLineFunctor (pullback_cover (pullback_cover cover f) g) ⟶
      pullbackDataFunctor cover (f.comp g) ⋙ fixedSiteLineFunctor (pullback_cover (pullback_cover cover f) g) => a.app d)
    (((fixedSiteLineFullyFaithful (O := S) (pullback_cover (pullback_cover cover f) g)).whiskeringRight
      (LineData O U)).map_preimage
      (X := pullbackDataFunctor cover f ⋙ pullbackDataFunctor (pullback_cover cover f) g)
      (Y := pullbackDataFunctor cover (f.comp g))
      (Functor.isoWhiskerLeft (pullbackDataFunctor cover f)
          (fixedSitePullbackNatIso (pullback_cover cover f) g).symm ≪≫
        Functor.isoWhiskerRight (fixedSitePullbackNatIso cover f).symm (Line.pullbackFunctor g) ≪≫
        Functor.isoWhiskerLeft (fixedSiteLineFunctor cover) (Line.pullbackCompNatIso f g) ≪≫
        fixedSitePullbackNatIso cover (f.comp g)).hom)
theorem pullbackDataComp_coherence (d : LineData O U) :
    (Line.pullbackFunctor g).map (fixedSitePullbackIso cover f d).hom ≫
      (fixedSitePullbackIso (pullback_cover cover f) g (pullbackLineData cover f d)).hom ≫
      (fixedSiteLineFunctor (pullback_cover (pullback_cover cover f) g)).map ((pullbackDataComp cover f g).hom.app d) =
    (((fixedSiteLineFunctor cover).obj d).pullbackComp f g).hom ≫
      (fixedSitePullbackIso cover (f.comp g) d).hom := by
  rw [pullbackDataComp_descent, Iso.hom_inv_id_assoc]
  change ((Line.pullbackFunctor g).mapIso (fixedSitePullbackIso cover f d)).hom ≫
    ((Line.pullbackFunctor g).mapIso (fixedSitePullbackIso cover f d)).inv ≫ _ = _
  rw [Iso.hom_inv_id_assoc]
def pullbackDataUnit (d : LineData O U) :
    Semilinear f ((fixedSiteLineFunctor cover).obj d).action
      ((fixedSiteLineFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d)).action :=
  (((fixedSiteLineFunctor cover).obj d).pullUnit f).postcomp (fixedSitePullbackIso cover f d).hom

def pullbackDataDoubleUnit (d : LineData O U) :
    Semilinear (f.comp g) ((fixedSiteLineFunctor cover).obj d).action
      ((fixedSiteLineFunctor (pullback_cover (pullback_cover cover f) g)).obj
        (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d))).action :=
  (pullbackDataUnit cover f d).comp (pullbackDataUnit (pullback_cover cover f) g (pullbackLineData cover f d))

theorem pullbackDataComp_unit (d : LineData O U) :
    (pullbackDataDoubleUnit cover f g d).postcomp
      ((fixedSiteLineFunctor (pullback_cover (pullback_cover cover f) g)).map ((pullbackDataComp cover f g).hom.app d)) =
    pullbackDataUnit cover (f.comp g) d := by
  let L := (fixedSiteLineFunctor cover).obj d
  let E := fixedSitePullbackIso cover f d
  let F := fixedSitePullbackIso (pullback_cover cover f) g (pullbackLineData cover f d)
  let a := (fixedSiteLineFunctor (pullback_cover (pullback_cover cover f) g)).map
    ((pullbackDataComp cover f g).hom.app d)
  have hu := Line.pullUnit_composition_postcomp f g L
    ((fixedSiteLineFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d)) E.hom F.hom
  have hl : ((L.pullUnit f).comp ((L.pullback f).pullUnit g)).postcomp (L.pullbackComp f g).hom =
      L.pullUnit (f.comp g) := by
    apply Semilinear.ext
    exact L.pullbackCompMap_section f g
  exact (congrArg (fun v => v.postcomp a) hu).trans
    (Semilinear.postcomp_three_comparison _ _ _ _ _ _ _
      (pullbackDataComp_coherence cover f g d) hl)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R) (d : LineData O U)
theorem pullbackDataUnit_determinesMaps : (pullbackDataUnit cover f d).DeterminesMaps := by
  have h : (((fixedSiteLineFunctor cover).obj d).pullUnit f).DeterminesMaps :=
    fun he => ((fixedSiteLineFunctor cover).obj d).pullback_hom_ext f he
  intro P a b he
  exact h.postcomp_iso (Line.actionFunctor.mapIso (fixedSitePullbackIso cover f d)) he
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i) (d : LineData O U)
theorem pullbackDataId_unit :
    (pullbackDataUnit cover (ScalarMap.id O) d).postcomp
      ((fixedSiteLineFunctor cover).map ((pullbackDataId cover).hom.app d)) =
    Semilinear.id ((fixedSiteLineFunctor cover).obj d).action := by
  have h := congrArg (fun a : ((fixedSiteLineFunctor cover).obj d).pullback (ScalarMap.id O) ⟶
      (fixedSiteLineFunctor cover).obj d => (((fixedSiteLineFunctor cover).obj d).pullUnit (ScalarMap.id O)).postcomp a)
    (pullbackDataId_coherence cover d)
  refine h.trans ?_
  apply Semilinear.ext
  exact ((fixedSiteLineFunctor cover).obj d).pullbackId_section
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (g : ScalarMap R S) (h : ScalarMap S Q) (d : LineData O U)
theorem pullbackDataDoubleUnit_determinesMaps : (pullbackDataDoubleUnit cover f g d).DeterminesMaps := by
  intro P a b he
  exact (Semilinear.DeterminesMaps.comp (pullbackDataUnit_determinesMaps cover f d)
    (pullbackDataUnit_determinesMaps (pullback_cover cover f) g (pullbackLineData cover f d))) he

def pullbackDataTripleUnit :
    Semilinear ((f.comp g).comp h) ((fixedSiteLineFunctor cover).obj d).action
      ((fixedSiteLineFunctor (pullback_cover (pullback_cover (pullback_cover cover f) g) h)).obj
        (pullbackLineData (pullback_cover (pullback_cover cover f) g) h
          (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d)))).action :=
  (pullbackDataDoubleUnit cover f g d).comp
    (pullbackDataUnit (pullback_cover (pullback_cover cover f) g) h
      (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d)))
theorem pullbackDataTripleUnit_eq : pullbackDataTripleUnit cover f g h d =
    (pullbackDataDoubleUnit cover f g d).comp
      (pullbackDataUnit (pullback_cover (pullback_cover cover f) g) h
        (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d))) := rfl

theorem pullbackDataTripleUnit_determinesMaps : (pullbackDataTripleUnit cover f g h d).DeterminesMaps := by
  rw [pullbackDataTripleUnit_eq]
  intro P a b he
  exact (Semilinear.DeterminesMaps.comp (pullbackDataDoubleUnit_determinesMaps cover f g d)
    (pullbackDataUnit_determinesMaps (pullback_cover (pullback_cover cover f) g) h
      (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d)))) he
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) {d e : LineData O U}
theorem pullbackDataUnit_naturality (a : d ⟶ e) :
    (pullbackDataUnit cover f d).postcomp
      ((fixedSiteLineFunctor (pullback_cover cover f)).map ((pullbackDataFunctor cover f).map a)) =
    (pullbackDataUnit cover f e).precomp ((fixedSiteLineFunctor cover).map a) :=
  Semilinear.postcomp_square _ _ _ _ _ _ _
    ((fixedSitePullbackNatIso cover f).hom.naturality a)
    (((fixedSiteLineFunctor cover).obj d).pullUnit_naturality f ((fixedSiteLineFunctor cover).map a))
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (g : ScalarMap R S) (h : ScalarMap S Q) (d : LineData O U)
/-- The two comparison paths for three displayed scalar pullbacks coincide. -/
theorem pullbackData_associativity :
    (pullbackDataFunctor (pullback_cover cover (f.comp g)) h).map ((pullbackDataComp cover f g).hom.app d) ≫
      (pullbackDataComp cover (f.comp g) h).hom.app d =
    (pullbackDataComp (pullback_cover cover f) g h).hom.app (pullbackLineData cover f d) ≫
      (pullbackDataComp cover f (g.comp h)).hom.app d := by
  apply (fixedSiteLineFullyFaithful (pullback_cover (pullback_cover (pullback_cover cover f) g) h)).map_injective
  rw [Functor.map_comp, Functor.map_comp]
  apply Semilinear.DeterminesMaps.postcomp_injective
    (v := pullbackDataTripleUnit cover f g h d) (pullbackDataTripleUnit_determinesMaps cover f g h d)
  rw [pullbackDataTripleUnit_eq, pullbackDataDoubleUnit]
  have hu := Semilinear.triple_paths
    (pullbackDataUnit cover f d)
    (pullbackDataUnit (pullback_cover cover f) g (pullbackLineData cover f d))
    (pullbackDataUnit (pullback_cover (pullback_cover cover f) g) h
      (pullbackLineData (pullback_cover cover f) g (pullbackLineData cover f d)))
    (pullbackDataUnit cover (f.comp g) d)
    (pullbackDataUnit (pullback_cover cover (f.comp g)) h (pullbackLineData cover (f.comp g) d))
    (pullbackDataUnit (pullback_cover cover f) (g.comp h) (pullbackLineData cover f d))
    (pullbackDataUnit cover ((f.comp g).comp h) d)
    _ _ _ _ _
    (pullbackDataComp_unit cover f g d)
    (pullbackDataUnit_naturality (pullback_cover cover (f.comp g)) h ((pullbackDataComp cover f g).hom.app d))
    (pullbackDataComp_unit cover (f.comp g) h d)
    (pullbackDataComp_unit (pullback_cover cover f) g h (pullbackLineData cover f d))
    (pullbackDataComp_unit cover f (g.comp h) d)
  exact hu

end BandScalarSheaf.DisplayOpenActionData



namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ x : Y, ∃ i, x ∈ U i)
    (f : ScalarMap O R) (d : LineData O U)
theorem pullbackData_left_identity :
    (pullbackDataFunctor cover f).map ((pullbackDataId cover).hom.app d) =
      (pullbackDataComp cover (ScalarMap.id O) f).hom.app d := by
  apply (fixedSiteLineFullyFaithful (pullback_cover cover f)).map_injective
  apply Semilinear.DeterminesMaps.postcomp_injective
    (v := pullbackDataDoubleUnit cover (ScalarMap.id O) f d)
    (pullbackDataDoubleUnit_determinesMaps cover (ScalarMap.id O) f d)
  exact Semilinear.left_unit_paths _ _ _ _ _ _ (pullbackDataId_unit cover d)
    (pullbackDataUnit_naturality cover f ((pullbackDataId cover).hom.app d))
    (pullbackDataComp_unit cover (ScalarMap.id O) f d)
theorem pullbackData_right_identity :
    (pullbackDataId (pullback_cover cover f)).hom.app (pullbackLineData cover f d) =
      (pullbackDataComp cover f (ScalarMap.id R)).hom.app d := by
  apply (fixedSiteLineFullyFaithful (pullback_cover cover f)).map_injective
  apply Semilinear.DeterminesMaps.postcomp_injective
    (v := pullbackDataDoubleUnit cover f (ScalarMap.id R) d)
    (pullbackDataDoubleUnit_determinesMaps cover f (ScalarMap.id R) d)
  exact Semilinear.right_unit_paths _ _ _ _
    (pullbackDataId_unit (pullback_cover cover f) (pullbackLineData cover f d))
    (pullbackDataComp_unit cover f (ScalarMap.id R) d)
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
def refinementTensorDescent (d e : LineData O U) :
    (fixedSiteLineFunctor coverV).obj (refinementLineData V r hV cover (tensorLineData cover d e)) ≅
    (fixedSiteLineFunctor coverV).obj (tensorLineData coverV
      (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)) :=
  (fixedSiteRefinementIso V r hV cover coverV (tensorLineData cover d e)).symm ≪≫
    (fixedSiteTensor cover d e).symm ≪≫
    ((fixedSiteLineFunctor cover).obj d).tensorIso ((fixedSiteLineFunctor cover).obj e)
      (fixedSiteRefinementIso V r hV cover coverV d) (fixedSiteRefinementIso V r hV cover coverV e) ≪≫
    fixedSiteTensor coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)
def refinementTensor (d e : LineData O U) :
    refinementLineData V r hV cover (tensorLineData cover d e) ≅
      tensorLineData coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e) :=
  (fixedSiteLineFullyFaithful coverV).preimageIso (refinementTensorDescent V r hV cover coverV d e)
theorem refinementTensor_descent (d e : LineData O U) :
    (fixedSiteLineFunctor coverV).map (refinementTensor V r hV cover coverV d e).hom =
      (refinementTensorDescent V r hV cover coverV d e).hom :=
  (fixedSiteLineFullyFaithful coverV).map_preimage _
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementTensor_coherence (d e : LineData O U) :
    (fixedSiteTensor cover d e).hom ≫
      (fixedSiteRefinementIso V r hV cover coverV (tensorLineData cover d e)).hom ≫
      (fixedSiteLineFunctor coverV).map (refinementTensor V r hV cover coverV d e).hom =
    ((fixedSiteLineFunctor cover).obj d).tensorMap ((fixedSiteLineFunctor cover).obj e)
      (fixedSiteRefinementIso V r hV cover coverV d).hom (fixedSiteRefinementIso V r hV cover coverV e).hom ≫
      (fixedSiteTensor coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom := by
  rw [refinementTensor_descent]
  dsimp only [refinementTensorDescent, Iso.trans_hom, Iso.symm_hom, Line.tensorIso]
  simp only [Iso.hom_inv_id_assoc]
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementTensor_pair (d e : LineData O U) (W : Opens X)
    (x : ((fixedSiteLineFunctor cover).obj d).Sections W)
    (y : ((fixedSiteLineFunctor cover).obj e).Sections W) :
    ((fixedSiteTensor cover d e).hom ≫
      (fixedSiteRefinementIso V r hV cover coverV (tensorLineData cover d e)).hom ≫
      (fixedSiteLineFunctor coverV).map (refinementTensor V r hV cover coverV d e).hom).hom.app (op W)
      (((fixedSiteLineFunctor cover).obj d).tensorPair ((fixedSiteLineFunctor cover).obj e) W x y) =
    (fixedSiteTensor coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom.hom.app (op W)
      (((fixedSiteLineFunctor coverV).obj (refinementLineData V r hV cover d)).tensorPair
        ((fixedSiteLineFunctor coverV).obj (refinementLineData V r hV cover e)) W
        ((fixedSiteRefinementIso V r hV cover coverV d).hom.hom.app (op W) x)
        ((fixedSiteRefinementIso V r hV cover coverV e).hom.hom.app (op W) y)) := by
  rw [refinementTensor_coherence]
  exact congrArg
    ((fixedSiteTensor coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom.hom.app (op W))
    (((fixedSiteLineFunctor cover).obj d).tensorMap_pair ((fixedSiteLineFunctor cover).obj e)
      (fixedSiteRefinementIso V r hV cover coverV d).hom (fixedSiteRefinementIso V r hV cover coverV e).hom W x y)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandScalarSheaf.NativeOpenActionData (pullback_cover)
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ y : Y, ∃ i, y ∈ U i)
    (f : ScalarMap O R) (d e : LineData O U)
def pullbackTensorDescent :
    (fixedSiteLineFunctor (pullback_cover cover f)).obj (pullbackLineData cover f (tensorLineData cover d e)) ≅
    (fixedSiteLineFunctor (pullback_cover cover f)).obj (tensorLineData (pullback_cover cover f)
      (pullbackLineData cover f d) (pullbackLineData cover f e)) :=
  (fixedSitePullbackIso cover f (tensorLineData cover d e)).symm ≪≫
    ((fixedSiteLineFunctor cover).obj (tensorLineData cover d e)).pullbackIso f
      (fixedSiteTensor cover d e).symm ≪≫
    ((fixedSiteLineFunctor cover).obj d).pullbackTensor ((fixedSiteLineFunctor cover).obj e) f ≪≫
    (((fixedSiteLineFunctor cover).obj d).pullback f).tensorIso
      (((fixedSiteLineFunctor cover).obj e).pullback f)
      (fixedSitePullbackIso cover f d) (fixedSitePullbackIso cover f e) ≪≫
    fixedSiteTensor (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)
def pullbackTensorData :
    pullbackLineData cover f (tensorLineData cover d e) ≅
    tensorLineData (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e) :=
  (fixedSiteLineFullyFaithful (pullback_cover cover f)).preimageIso (pullbackTensorDescent cover f d e)
theorem pullbackTensorData_descent :
    (fixedSiteLineFunctor (pullback_cover cover f)).map (pullbackTensorData cover f d e).hom =
      (pullbackTensorDescent cover f d e).hom :=
  (fixedSiteLineFullyFaithful (pullback_cover cover f)).map_preimage _
theorem pullbackTensorData_coherence :
    (((fixedSiteLineFunctor cover).obj d).tensor ((fixedSiteLineFunctor cover).obj e)).pullbackMap f
        (fixedSiteTensor cover d e).hom ≫
      (fixedSitePullbackIso cover f (tensorLineData cover d e)).hom ≫
      (fixedSiteLineFunctor (pullback_cover cover f)).map (pullbackTensorData cover f d e).hom =
    (((fixedSiteLineFunctor cover).obj d).pullbackTensor ((fixedSiteLineFunctor cover).obj e) f).hom ≫
      (((fixedSiteLineFunctor cover).obj d).pullback f).tensorMap
        (((fixedSiteLineFunctor cover).obj e).pullback f)
        (fixedSitePullbackIso cover f d).hom (fixedSitePullbackIso cover f e).hom ≫
      (fixedSiteTensor (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom := by
  rw [pullbackTensorData_descent]
  dsimp only [pullbackTensorDescent, Iso.trans_hom, Iso.symm_hom, Line.pullbackIso, Line.tensorIso]
  simp only [Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← Line.pullbackMap_comp, Iso.hom_inv_id, Line.pullbackMap_id, Category.id_comp]
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
theorem fixedSiteTensorMap_descent {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    (fixedSiteLineFunctor cover).map (tensorLineDataMap cover a b) =
      (fixedSiteTensor cover d e).inv ≫
        ((fixedSiteLineFunctor cover).obj d).tensorMap ((fixedSiteLineFunctor cover).obj e)
          ((fixedSiteLineFunctor cover).map a) ((fixedSiteLineFunctor cover).map b) ≫
        (fixedSiteTensor cover d' e').hom := by
  apply (cancel_epi (fixedSiteTensor cover d e).hom).mp
  simpa only [Iso.hom_inv_id_assoc] using (fixedSiteTensor_naturality cover a b).symm
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
variable {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (coverV : ∀ x : X, ∃ a, x ∈ V a)
theorem refinementTensor_naturality {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    (refinementFunctor V r hV cover coverV).map (tensorLineDataMap cover a b) ≫
      (refinementTensor V r hV cover coverV d' e').hom =
    (refinementTensor V r hV cover coverV d e).hom ≫
      tensorLineDataMap coverV ((refinementFunctor V r hV cover coverV).map a)
        ((refinementFunctor V r hV cover coverV).map b) := by
  apply (fixedSiteLineFullyFaithful coverV).map_injective
  simp only [Functor.map_comp, refinementTensor_descent, refinementMap_descent, fixedSiteTensorMap_descent]
  dsimp only [refinementTensorDescent, Iso.trans_hom, Iso.symm_hom, Line.tensorIso]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  have ht := Line.tensorMap_conjugate ((fixedSiteLineFunctor cover).map a)
    ((fixedSiteLineFunctor cover).map b)
    (fixedSiteRefinementIso V r hV cover coverV d) (fixedSiteRefinementIso V r hV cover coverV e)
    (fixedSiteRefinementIso V r hV cover coverV d') (fixedSiteRefinementIso V r hV cover coverV e')
  simpa only [Category.assoc, refinementFunctor_obj] using congrArg (fun k =>
    (fixedSiteRefinementIso V r hV cover coverV (tensorLineData cover d e)).inv ≫
      (fixedSiteTensor cover d e).inv ≫ k ≫
      (fixedSiteTensor coverV (refinementLineData V r hV cover d') (refinementLineData V r hV cover e')).hom) ht
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
def refinementPullbackDescent (d : LineData O U) :
    (fixedSiteLineFunctor (pullback_cover coverV f)).obj
      (pullbackLineData coverV f (refinementLineData V r hV cover d)) ≅
    (fixedSiteLineFunctor (pullback_cover coverV f)).obj
      (refinementLineData (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullbackLineData cover f d)) :=
  (fixedSitePullbackIso coverV f (refinementLineData V r hV cover d)).symm ≪≫
    (Line.pullbackFunctor f).mapIso (fixedSiteRefinementIso V r hV cover coverV d).symm ≪≫
    fixedSitePullbackIso cover f d ≪≫
    fixedSiteRefinementIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
      (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d)
def refinementPullback (d : LineData O U) :
    pullbackLineData coverV f (refinementLineData V r hV cover d) ≅
      refinementLineData (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullbackLineData cover f d) :=
  (fixedSiteLineFullyFaithful (pullback_cover coverV f)).preimageIso
    (refinementPullbackDescent f V r hV cover coverV d)
theorem refinementPullback_descent (d : LineData O U) :
    (fixedSiteLineFunctor (pullback_cover coverV f)).map (refinementPullback f V r hV cover coverV d).hom =
      (refinementPullbackDescent f V r hV cover coverV d).hom :=
  (fixedSiteLineFullyFaithful (pullback_cover coverV f)).map_preimage _
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
def refinementPullbackNatIso :
    refinementFunctor V r hV cover coverV ⋙ pullbackDataFunctor coverV f ≅
      pullbackDataFunctor cover f ⋙ refinementFunctor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) :=
  ((fixedSiteLineFullyFaithful (pullback_cover coverV f)).whiskeringRight (LineData O U)).preimageIso
    (Functor.isoWhiskerLeft (refinementFunctor V r hV cover coverV) (fixedSitePullbackNatIso coverV f).symm ≪≫
      Functor.isoWhiskerRight (fixedSiteRefinementNatIso V r hV cover coverV).symm (Line.pullbackFunctor f) ≪≫
      fixedSitePullbackNatIso cover f ≪≫
      Functor.isoWhiskerLeft (pullbackDataFunctor cover f)
        (fixedSiteRefinementNatIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
          (pullback_cover cover f) (pullback_cover coverV f)))
theorem refinementPullbackNatIso_app (d : LineData O U) :
    (refinementPullbackNatIso f V r hV cover coverV).app d = refinementPullback f V r hV cover coverV d := by
  apply Iso.ext
  rfl
theorem refinementPullback_naturality {d e : LineData O U} (a : d ⟶ e) :
    (pullbackDataFunctor coverV f).map ((refinementFunctor V r hV cover coverV).map a) ≫
      (refinementPullback f V r hV cover coverV e).hom =
    (refinementPullback f V r hV cover coverV d).hom ≫
      (refinementFunctor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f)).map ((pullbackDataFunctor cover f).map a) :=
  (refinementPullbackNatIso f V r hV cover coverV).hom.naturality a
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
theorem refinementPullback_coherence (d : LineData O U) :
    (Line.pullbackFunctor f).map (fixedSiteRefinementIso V r hV cover coverV d).hom ≫
      (fixedSitePullbackIso coverV f (refinementLineData V r hV cover d)).hom ≫
      (fixedSiteLineFunctor (pullback_cover coverV f)).map (refinementPullback f V r hV cover coverV d).hom =
    (fixedSitePullbackIso cover f d).hom ≫
      (fixedSiteRefinementIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d)).hom := by
  rw [refinementPullback_descent]
  dsimp only [refinementPullbackDescent, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id, (Line.pullbackFunctor f).map_id, Category.id_comp]
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
theorem refinementPullback_unit (d : LineData O U) :
    ((pullbackDataUnit coverV f (refinementLineData V r hV cover d)).precomp
      (fixedSiteRefinementIso V r hV cover coverV d).hom).postcomp
      ((fixedSiteLineFunctor (pullback_cover coverV f)).map (refinementPullback f V r hV cover coverV d).hom) =
    (pullbackDataUnit cover f d).postcomp
      (fixedSiteRefinementIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d)).hom :=
  Semilinear.precomp_postcomp_square _ _ _ _ _ _ _ _
    (((fixedSiteLineFunctor cover).obj d).pullUnit_naturality f
      (fixedSiteRefinementIso V r hV cover coverV d).hom)
    (refinementPullback_coherence f V r hV cover coverV d)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
open BandLine
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
theorem refinementPullback_section (d : LineData O U) (W : Opens Y)
    (s : ((fixedSiteLineFunctor cover).obj d).Sections W) :
    (((pullbackDataUnit coverV f (refinementLineData V r hV cover d)).precomp
      (fixedSiteRefinementIso V r hV cover coverV d).hom).postcomp
      ((fixedSiteLineFunctor (pullback_cover coverV f)).map
        (refinementPullback f V r hV cover coverV d).hom)).app W s =
    ((pullbackDataUnit cover f d).postcomp
      (fixedSiteRefinementIso (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d)).hom).app W s :=
  congrArg (fun q => q.app W s) (refinementPullback_unit f V r hV cover coverV d)
end BandScalarSheaf.DisplayOpenActionData
private def tensorPullbackRecovery
    {A B C D : Type u} [Category A] [Category B] [Category C] [Category D]
    (F : A ⥤ C) (G : B ⥤ D) (P : A ⥤ B) (Q : C ⥤ D)
    (TA : A × A ⥤ A) (TB : B × B ⥤ B) (TC : C × C ⥤ C) (TD : D × D ⥤ D)
    (k : F.prod F ⋙ TC ≅ TA ⋙ F) (l : G.prod G ⋙ TD ≅ TB ⋙ G)
    (e : F ⋙ Q ≅ P ⋙ G) (t : TC ⋙ Q ≅ Q.prod Q ⋙ TD) :
    TA ⋙ P ⋙ G ≅ P.prod P ⋙ TB ⋙ G :=
  Functor.isoWhiskerLeft TA e.symm ≪≫
    Functor.isoWhiskerRight k.symm Q ≪≫
    Functor.isoWhiskerLeft (F.prod F) t ≪≫
    Functor.isoWhiskerRight (NatIso.prod e e) TD ≪≫
    Functor.isoWhiskerLeft (P.prod P) l
namespace BandLine.Line
variable {X : TopCat.{u}} (O : TopCat.Sheaf BandCat.{u} X)
def tensorFunctor : Line O × Line O ⥤ Line O where
  obj p := p.1.tensor p.2
  map a := Line.tensorMap _ _ a.1 a.2
  map_id p := p.1.tensorMap_id p.2
  map_comp a b := Line.tensorMap_comp _ _ a.1 a.2 b.1 b.2
variable {Y : TopCat.{u}} {R : TopCat.Sheaf BandCat.{u} Y} (f : ScalarMap O R)
def pullbackTensorNatIso : tensorFunctor O ⋙ pullbackFunctor f ≅
    (pullbackFunctor f).prod (pullbackFunctor f) ⋙ tensorFunctor R :=
  NatIso.ofComponents (fun p => p.1.pullbackTensor p.2 f)
    (fun a => Line.pullbackTensor_naturality _ _ f a.1 a.2)
end BandLine.Line
namespace BandScalarSheaf.DisplayOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
def tensorDataFunctor : LineData O U × LineData O U ⥤ LineData O U where
  obj p := tensorLineData cover p.1 p.2
  map a := tensorLineDataMap cover a.1 a.2
  map_id p := tensorLineDataMap_id cover p.1 p.2
  map_comp a b := tensorLineDataMap_comp cover a.1 a.2 b.1 b.2
def fixedSiteTensorNatIso :
    (fixedSiteLineFunctor cover).prod (fixedSiteLineFunctor cover) ⋙ Line.tensorFunctor O ≅
      tensorDataFunctor cover ⋙ fixedSiteLineFunctor cover :=
  NatIso.ofComponents (fun p => fixedSiteTensor cover p.1 p.2)
    (fun a => fixedSiteTensor_naturality cover a.1 a.2)
end BandScalarSheaf.DisplayOpenActionData
namespace BandScalarSheaf.DisplayOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R)
def pullbackTensorDataNatIso :
    tensorDataFunctor cover ⋙ pullbackDataFunctor cover f ≅
      (pullbackDataFunctor cover f).prod (pullbackDataFunctor cover f) ⋙ tensorDataFunctor (pullback_cover cover f) :=
  ((fixedSiteLineFullyFaithful (pullback_cover cover f)).whiskeringRight (LineData O U × LineData O U)).preimageIso
    (tensorPullbackRecovery (fixedSiteLineFunctor cover) (fixedSiteLineFunctor (pullback_cover cover f))
      (pullbackDataFunctor cover f) (Line.pullbackFunctor f)
      (tensorDataFunctor cover) (tensorDataFunctor (pullback_cover cover f))
      (Line.tensorFunctor O) (Line.tensorFunctor R)
      (fixedSiteTensorNatIso cover) (fixedSiteTensorNatIso (pullback_cover cover f))
      (fixedSitePullbackNatIso cover f) (Line.pullbackTensorNatIso O f))

theorem pullbackTensorDataNatIso_app (d e : LineData O U) :
    (pullbackTensorDataNatIso cover f).app (d,e) = pullbackTensorData cover f d e := by
  apply Iso.ext
  rfl
theorem pullbackTensorData_naturality {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    (pullbackDataFunctor cover f).map (tensorLineDataMap cover a b) ≫ (pullbackTensorData cover f d' e').hom =
      (pullbackTensorData cover f d e).hom ≫
        tensorLineDataMap (pullback_cover cover f) ((pullbackDataFunctor cover f).map a)
          ((pullbackDataFunctor cover f).map b) := by
  have h := (pullbackTensorDataNatIso cover f).hom.naturality (show (d,e) ⟶ (d',e') from (a,b))
  change (pullbackDataFunctor cover f).map (tensorLineDataMap cover a b) ≫
      ((pullbackTensorDataNatIso cover f).app (d',e')).hom =
    ((pullbackTensorDataNatIso cover f).app (d,e)).hom ≫
      tensorLineDataMap (pullback_cover cover f) ((pullbackDataFunctor cover f).map a)
        ((pullbackDataFunctor cover f).map b) at h
  rw [pullbackTensorDataNatIso_app, pullbackTensorDataNatIso_app] at h
  exact h
end BandScalarSheaf.DisplayOpenActionData

namespace BandScalarSheaf.DisplayOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ y : Y, ∃ i, y ∈ U i)
    (f : ScalarMap O R) (d e : LineData O U)
theorem pullbackTensorData_pair (W : Opens Y)
    (s : ((fixedSiteLineFunctor cover).obj d).Sections W)
    (t : ((fixedSiteLineFunctor cover).obj e).Sections W) :
    ((((fixedSiteLineFunctor cover).obj d).tensor ((fixedSiteLineFunctor cover).obj e)).pullbackMap f
        (fixedSiteTensor cover d e).hom ≫
      (fixedSitePullbackIso cover f (tensorLineData cover d e)).hom ≫
      (fixedSiteLineFunctor (pullback_cover cover f)).map (pullbackTensorData cover f d e).hom).hom.app (op (f.pre W))
      ((((fixedSiteLineFunctor cover).obj d).tensor ((fixedSiteLineFunctor cover).obj e)).pullbackSection f W
        (((fixedSiteLineFunctor cover).obj d).tensorPair ((fixedSiteLineFunctor cover).obj e) W s t)) =
    ((((fixedSiteLineFunctor cover).obj d).pullback f).tensorMap
        (((fixedSiteLineFunctor cover).obj e).pullback f)
        (fixedSitePullbackIso cover f d).hom (fixedSitePullbackIso cover f e).hom ≫
      (fixedSiteTensor (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom).hom.app (op (f.pre W))
      ((((fixedSiteLineFunctor cover).obj d).pullback f).tensorPair
        (((fixedSiteLineFunctor cover).obj e).pullback f) (f.pre W)
        (((fixedSiteLineFunctor cover).obj d).pullbackSection f W s)
        (((fixedSiteLineFunctor cover).obj e).pullbackSection f W t)) := by
  rw [pullbackTensorData_coherence]
  exact congrArg (fun q =>
    ((((fixedSiteLineFunctor cover).obj d).pullback f).tensorMap
        (((fixedSiteLineFunctor cover).obj e).pullback f)
        (fixedSitePullbackIso cover f d).hom (fixedSitePullbackIso cover f e).hom ≫
      (fixedSiteTensor (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom).hom.app (op (f.pre W)) q)
    (((fixedSiteLineFunctor cover).obj d).pullbackTensor_pair ((fixedSiteLineFunctor cover).obj e) f W s t)
end BandScalarSheaf.DisplayOpenActionData

namespace BandLine.Line
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    {O : TopCat.Sheaf BandCat.{u} X} (L M : Line O)
theorem pullbackOpenIso_tensor :
    (L.pullbackTensor M (ScalarMap.openEmbedding hj O)).hom ≫
      (L.pullback (ScalarMap.openEmbedding hj O)).tensorMap (M.pullback (ScalarMap.openEmbedding hj O))
        (L.pullbackOpenIso hj).hom (M.pullbackOpenIso hj).hom ≫
      (L.tensorOnOpenIso M hj).hom = ((L.tensor M).pullbackOpenIso hj).hom := by
  apply L.pullbackTensor_hom_ext M (ScalarMap.openEmbedding hj O)
  intro W s t
  change (L.tensorOnOpenIso M hj).hom.hom.app _
    (((L.pullback (ScalarMap.openEmbedding hj O)).tensorMap (M.pullback (ScalarMap.openEmbedding hj O))
      (L.pullbackOpenIso hj).hom (M.pullbackOpenIso hj).hom).hom.app _
      ((L.pullbackTensor M (ScalarMap.openEmbedding hj O)).hom.hom.app _
        ((L.tensor M).pullbackSection (ScalarMap.openEmbedding hj O) W (L.tensorPair M W s t)))) =
    ((L.tensor M).pullbackOpenIso hj).hom.hom.app _
      ((L.tensor M).pullbackSection (ScalarMap.openEmbedding hj O) W (L.tensorPair M W s t))
  rw [pullbackTensor_pair, tensorMap_pair]
  change (L.tensorOnOpenIso M hj).hom.hom.app (op ((Opens.map j).obj W))
    ((L.onOpen hj).tensorPair (M.onOpen hj) ((Opens.map j).obj W)
      ((L.pullbackOpenIso hj).hom.hom.app (op ((Opens.map j).obj W))
        (L.pullbackSection (ScalarMap.openEmbedding hj O) W s))
      ((M.pullbackOpenIso hj).hom.hom.app (op ((Opens.map j).obj W))
        (M.pullbackSection (ScalarMap.openEmbedding hj O) W t))) =
    ((L.tensor M).pullbackOpenIso hj).hom.hom.app (op ((Opens.map j).obj W))
      ((L.tensor M).pullbackSection (ScalarMap.openEmbedding hj O) W (L.tensorPair M W s t))
  rw [L.pullbackOpenIso_section hj W s, M.pullbackOpenIso_section hj W t,
    (L.tensor M).pullbackOpenIso_section hj W (L.tensorPair M W s t)]
  rw [tensorOnOpenIso_pair]
  exact (L.tensorPair_restrict M (hj.isOpenMap.adjunction.counit.app W).le s t).symm
end BandLine.Line

namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {i : Z ⟶ Y} {j : T ⟶ X}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (f : ScalarMap O R) (g : ScalarMap (BandScalarSheaf.onOpen hi O) (BandScalarSheaf.onOpen hj R))
    (h : (ScalarMap.openEmbedding hi O).comp g = f.comp (ScalarMap.openEmbedding hj R))
    (L M : Line O)
theorem openSquareBaseChange_tensor_inv :
    ((L.onOpen hi).tensor (M.onOpen hi)).pullbackMap g (L.tensorOnOpenIso M hi).hom ≫
      (openSquareBaseChange hi hj f g h (L.tensor M)).inv ≫
      (L.pullbackTensor M f).hom.onOpen hj ≫
      ((L.pullback f).tensorOnOpenIso (M.pullback f) hj).inv =
    ((L.onOpen hi).pullbackTensor (M.onOpen hi) g).hom ≫
      ((L.onOpen hi).pullback g).tensorMap ((M.onOpen hi).pullback g)
        (openSquareBaseChange hi hj f g h L).inv (openSquareBaseChange hi hj f g h M).inv := by
  apply (L.onOpen hi).pullbackTensor_hom_ext (M.onOpen hi) g
  intro V s t
  change ((L.pullback f).tensorOnOpenIso (M.pullback f) hj).inv.hom.app (op (g.pre V))
    (((L.pullbackTensor M f).hom.onOpen hj).hom.app (op (g.pre V))
      ((openSquareBaseChange hi hj f g h (L.tensor M)).inv.hom.app (op (g.pre V))
        ((((L.onOpen hi).tensor (M.onOpen hi)).pullbackMap g (L.tensorOnOpenIso M hi).hom).hom.app (op (g.pre V))
          (((L.onOpen hi).tensor (M.onOpen hi)).pullbackSection g V
            ((L.onOpen hi).tensorPair (M.onOpen hi) V s t))))) =
    (((L.onOpen hi).pullback g).tensorMap ((M.onOpen hi).pullback g)
      (openSquareBaseChange hi hj f g h L).inv (openSquareBaseChange hi hj f g h M).inv).hom.app (op (g.pre V))
      (((L.onOpen hi).pullbackTensor (M.onOpen hi) g).hom.hom.app (op (g.pre V))
        (((L.onOpen hi).tensor (M.onOpen hi)).pullbackSection g V
          ((L.onOpen hi).tensorPair (M.onOpen hi) V s t)))
  rw [pullbackMap_section, tensorOnOpenIso_pair, openSquareBaseChange_inv_section,
    pullbackTensor_pair, tensorMap_pair, openSquareBaseChange_inv_section, openSquareBaseChange_inv_section]
  change ((L.pullback f).tensorOnOpenIso (M.pullback f) hj).inv.hom.app _
    ((L.pullbackTensor M f).hom.hom.app _ ((L.tensor M).pullback f |>.action.restrict _
      ((L.tensor M).pullbackSection f _ (L.tensorPair M _ s t)))) = _
  rw [(L.pullbackTensor M f).hom.naturality, pullbackTensor_pair, tensorPair_restrict]
  exact (L.pullback f).tensorOnOpenIso_inv_pair (M.pullback f) hj (g.pre V) _ _
end BandLine.Line

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U V : Opens X}
    (h : V ≤ U) (L M : Line O)
theorem restrictionInclusionIso_inv :
    (L.restrictionInclusionIso h).inv =
      (openSquareBaseChange U.isOpenEmbedding V.isOpenEmbedding (ScalarMap.id O)
        (ScalarMap.inclusion O h) (ScalarMap.inclusion_square O h) L).inv ≫
      L.pullbackId.hom.onOpen V.isOpenEmbedding := rfl
theorem restrictionInclusionIso_tensor_inv :
    ((L.onOpen U.isOpenEmbedding).tensor (M.onOpen U.isOpenEmbedding)).pullbackMap (ScalarMap.inclusion O h)
        (L.tensorOnOpenIso M U.isOpenEmbedding).hom ≫
      ((L.tensor M).restrictionInclusionIso h).inv =
    ((L.onOpen U.isOpenEmbedding).pullbackTensor (M.onOpen U.isOpenEmbedding) (ScalarMap.inclusion O h)).hom ≫
      ((L.onOpen U.isOpenEmbedding).pullback (ScalarMap.inclusion O h)).tensorMap
        ((M.onOpen U.isOpenEmbedding).pullback (ScalarMap.inclusion O h))
        (L.restrictionInclusionIso h).inv (M.restrictionInclusionIso h).inv ≫
      (L.tensorOnOpenIso M V.isOpenEmbedding).hom := by
  rw [restrictionInclusionIso_inv, restrictionInclusionIso_inv, restrictionInclusionIso_inv, tensorMap_comp]
  simp only [Category.assoc]
  rw [tensorOnOpenIso_naturality]
  have hb := openSquareBaseChange_tensor_inv U.isOpenEmbedding V.isOpenEmbedding
    (ScalarMap.id O) (ScalarMap.inclusion O h) (ScalarMap.inclusion_square O h) L M
  have hb' := congrArg (fun a => a ≫
    ((L.pullback (ScalarMap.id O)).tensorOnOpenIso (M.pullback (ScalarMap.id O)) V.isOpenEmbedding).hom ≫
    (Line.onOpenFunctor V.isOpenEmbedding).map
      ((L.pullback (ScalarMap.id O)).tensorMap (M.pullback (ScalarMap.id O))
        L.pullbackId.hom M.pullbackId.hom)) hb
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at hb'
  change _ = _ at hb'
  have hp := congrArg (Line.onOpenFunctor V.isOpenEmbedding).map (L.pullbackTensor_identity M)
  simp only [Functor.map_comp] at hp
  dsimp only [onOpenFunctor] at hp hb'
  rw [hp] at hb'
  exact hb'
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
    (d e : LineData O U) (j : κ)
theorem refinementTensor_local_square :
    (Line.onOpenFunctor (V j).isOpenEmbedding).map (tensorDescentIso cover d e).hom ≫
      (refinementLocalIso V r hV cover (tensorLineData cover d e) j).hom ≫
      (refinementTensor V r hV cover coverV d e).hom.hom.localMap j =
    (Line.onOpenFunctor (V j).isOpenEmbedding).map
      (((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
        (refinementDescentIso V r hV cover coverV d).hom (refinementDescentIso V r hV cover coverV e).hom) ≫
      (tensorLocalIso coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e) j).hom := by
  have hc := congrArg (Line.onOpenFunctor (V j).isOpenEmbedding).map
    (refinementTensor_coherence V r hV cover coverV d e)
  simp only [Functor.map_comp] at hc
  have hr := lineRecovery_naturality coverV (refinementTensor V r hV cover coverV d e).hom j
  have ht := tensorDescentIso_local coverV (refinementLineData V r hV cover d)
    (refinementLineData V r hV cover e) j
  have hq := refinementDescentIso_local V r hV cover coverV (tensorLineData cover d e) j
  have hh := congrArg (fun a => a ≫
    ((tensorLineData coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).obj.lineRecovery
      coverV (tensorLineData coverV (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).property j).hom) hc
  dsimp only [Line.onOpenFunctor] at hh
  simp only [Category.assoc] at hh
  rw [hr] at hh
  have hq' := congrArg (fun a =>
    (Line.onOpenFunctor (V j).isOpenEmbedding).map (tensorDescentIso cover d e).hom ≫ a ≫
      (localLineFunctor j).map (refinementTensor V r hV cover coverV d e).hom) hq
  have ht' := congrArg (fun a => (Line.onOpenFunctor (V j).isOpenEmbedding).map
    (((lineDescentFunctor cover).obj d).tensorMap ((lineDescentFunctor cover).obj e)
      (refinementDescentIso V r hV cover coverV d).hom (refinementDescentIso V r hV cover coverV e).hom) ≫ a) ht
  simp only [Category.assoc] at hq' ht'
  exact hq'.symm.trans (hh.trans ht')
end BandScalarSheaf.NativeOpenActionData

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U V : Opens X}
    (h : V ≤ U) (L M : Line O)
theorem restrictionInclusionIso_tensor :
    ((L.tensor M).restrictionInclusionIso h).hom ≫
      ((L.tensor M).onOpen U.isOpenEmbedding).pullbackMap (ScalarMap.inclusion O h)
        (L.tensorOnOpenIso M U.isOpenEmbedding).inv ≫
      ((L.onOpen U.isOpenEmbedding).pullbackTensor (M.onOpen U.isOpenEmbedding) (ScalarMap.inclusion O h)).hom =
    (L.tensorOnOpenIso M V.isOpenEmbedding).inv ≫
      (L.onOpen V.isOpenEmbedding).tensorMap (M.onOpen V.isOpenEmbedding)
        (L.restrictionInclusionIso h).hom (M.restrictionInclusionIso h).hom := by
  let a := ((L.onOpen U.isOpenEmbedding).tensor (M.onOpen U.isOpenEmbedding)).pullbackIso
    (ScalarMap.inclusion O h) (L.tensorOnOpenIso M U.isOpenEmbedding) ≪≫
      ((L.tensor M).restrictionInclusionIso h).symm
  let b := (L.onOpen U.isOpenEmbedding).pullbackTensor (M.onOpen U.isOpenEmbedding) (ScalarMap.inclusion O h) ≪≫
    ((L.onOpen U.isOpenEmbedding).pullback (ScalarMap.inclusion O h)).tensorIso
      ((M.onOpen U.isOpenEmbedding).pullback (ScalarMap.inclusion O h))
      (L.restrictionInclusionIso h).symm (M.restrictionInclusionIso h).symm ≪≫
    L.tensorOnOpenIso M V.isOpenEmbedding
  have he : a = b := Iso.ext (restrictionInclusionIso_tensor_inv h L M)
  have hi := congrArg Iso.inv he
  have hp := congrArg (fun c => c ≫
    ((L.onOpen U.isOpenEmbedding).pullbackTensor (M.onOpen U.isOpenEmbedding) (ScalarMap.inclusion O h)).hom) hi
  simpa only [a, b, Iso.trans_inv, Iso.symm_inv, pullbackIso, tensorIso,
    Category.assoc, Iso.inv_hom_id, Category.comp_id] using hp
end BandLine.Line
namespace BandLine.Line
variable {X Y : TopCat.{u}} {j : Y ⟶ X} (hj : Topology.IsOpenEmbedding j)
    {O : TopCat.Sheaf BandCat.{u} X} (L M : Line O) {L' M' : Line O}
theorem tensorOnOpenIso_inv_naturality (a : L ⟶ L') (b : M ⟶ M') :
    (onOpenFunctor hj).map (L.tensorMap M a b) ≫ (L'.tensorOnOpenIso M' hj).inv =
      (L.tensorOnOpenIso M hj).inv ≫
        (L.onOpen hj).tensorMap (M.onOpen hj) ((onOpenFunctor hj).map a) ((onOpenFunctor hj).map b) := by
  apply (cancel_epi (L.tensorOnOpenIso M hj).hom).mp
  simp only [Iso.hom_inv_id_assoc]
  have ht := congrArg (fun c => c ≫ (L'.tensorOnOpenIso M' hj).inv)
    (L.tensorOnOpenIso_naturality M hj a b)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id, onOpenFunctor] using ht.symm
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
    (d e : LineData O U) (j : κ)
theorem refinementTensor_local_recovery :
    (Line.onOpenFunctor (V j).isOpenEmbedding).map (tensorDescentIso cover d e).hom ≫
      (refinementLocalIso V r hV cover (tensorLineData cover d e) j).hom ≫
      (refinementTensor V r hV cover coverV d e).hom.hom.localMap j =
    (((lineDescentFunctor cover).obj d).tensorOnOpenIso ((lineDescentFunctor cover).obj e) (V j).isOpenEmbedding).inv ≫
      (((lineDescentFunctor cover).obj d).onOpen (V j).isOpenEmbedding).tensorMap
        (((lineDescentFunctor cover).obj e).onOpen (V j).isOpenEmbedding)
        (refinementLocalIso V r hV cover d j).hom (refinementLocalIso V r hV cover e j).hom := by
  rw [refinementTensor_local_square]
  dsimp only [tensorLocalIso, Iso.trans_hom, Iso.symm_hom, Line.tensorIso]
  rw [← Category.assoc, Line.tensorOnOpenIso_inv_naturality, Category.assoc]
  erw [← Line.tensorMap_comp]
  dsimp only [Line.onOpenFunctor]
  erw [refinementDescentIso_local V r hV cover coverV d j, refinementDescentIso_local V r hV cover coverV e j]
end BandScalarSheaf.NativeOpenActionData

namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U V : Opens X}
    (h : V ≤ U) (L M G : Line O)
    (A B : Line (BandScalarSheaf.onOpen U.isOpenEmbedding O))
    (k : L.tensor M ≅ G) (a : L.onOpen U.isOpenEmbedding ≅ A) (b : M.onOpen U.isOpenEmbedding ≅ B)
    (c : G.onOpen U.isOpenEmbedding ≅ A.tensor B)
    (hk : (onOpenFunctor U.isOpenEmbedding).map k.hom ≫ c.hom =
      (L.tensorOnOpenIso M U.isOpenEmbedding).inv ≫
        (L.onOpen U.isOpenEmbedding).tensorMap (M.onOpen U.isOpenEmbedding) a.hom b.hom)
include hk in
theorem restrictionInclusion_tensor_transport :
    (onOpenFunctor V.isOpenEmbedding).map k.hom ≫ (G.restrictionInclusionIso h).hom ≫
      (pullbackFunctor (ScalarMap.inclusion O h)).map c.hom ≫
      (A.pullbackTensor B (ScalarMap.inclusion O h)).hom =
    (L.tensorOnOpenIso M V.isOpenEmbedding).inv ≫
      (L.onOpen V.isOpenEmbedding).tensorMap (M.onOpen V.isOpenEmbedding)
        ((L.restrictionInclusionIso h).hom ≫ (pullbackFunctor (ScalarMap.inclusion O h)).map a.hom)
        ((M.restrictionInclusionIso h).hom ≫ (pullbackFunctor (ScalarMap.inclusion O h)).map b.hom) := by
  have hn := (restrictionInclusionNatIso h).hom.naturality k.hom
  change (onOpenFunctor V.isOpenEmbedding).map k.hom ≫ (G.restrictionInclusionIso h).hom =
    ((L.tensor M).restrictionInclusionIso h).hom ≫
      (pullbackFunctor (ScalarMap.inclusion O h)).map ((onOpenFunctor U.isOpenEmbedding).map k.hom) at hn
  rw [← Category.assoc ((onOpenFunctor V.isOpenEmbedding).map k.hom) _ _, hn]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hk, Functor.map_comp]
  simp only [Category.assoc]
  have ht := (L.onOpen U.isOpenEmbedding).pullbackTensor_naturality (M.onOpen U.isOpenEmbedding)
    (ScalarMap.inclusion O h) a.hom b.hom
  change (pullbackFunctor (ScalarMap.inclusion O h)).map
    ((L.onOpen U.isOpenEmbedding).tensorMap (M.onOpen U.isOpenEmbedding) a.hom b.hom) ≫
    (A.pullbackTensor B (ScalarMap.inclusion O h)).hom = _ at ht
  rw [ht]
  rw [tensorMap_comp]
  have hi := congrArg (fun z => z ≫
    ((L.onOpen U.isOpenEmbedding).pullback (ScalarMap.inclusion O h)).tensorMap
      ((M.onOpen U.isOpenEmbedding).pullback (ScalarMap.inclusion O h))
      ((pullbackFunctor (ScalarMap.inclusion O h)).map a.hom)
      ((pullbackFunctor (ScalarMap.inclusion O h)).map b.hom)) (restrictionInclusionIso_tensor h L M)
  simpa only [Category.assoc, pullbackFunctor] using hi
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    {κ : Type u} (V : κ → Opens X) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ x : X, ∃ i, x ∈ U i) (coverV : ∀ x : X, ∃ a, x ∈ V a)
    (d e : LineData O U) (j : κ)
theorem refinementLocalIso_hom :
    (refinementLocalIso V r hV cover d j).hom =
      (((lineDescentFunctor cover).obj d).restrictionInclusionIso (hV j)).hom ≫
        (Line.pullbackFunctor (ScalarMap.inclusion O (hV j))).map
          (d.obj.lineRecovery cover d.property (r j)).hom := rfl

theorem refinementTensor_local :
    (refinementTensor V r hV cover coverV d e).hom.hom.localMap j =
      ((d.obj.localLine d.property (r j)).pullbackTensor (e.obj.localLine e.property (r j))
        (ScalarMap.inclusion O (hV j))).hom := by
  apply (cancel_epi (refinementLocalIso V r hV cover (tensorLineData cover d e) j).hom).mp
  apply (cancel_epi ((Line.onOpenFunctor (V j).isOpenEmbedding).mapIso (tensorDescentIso cover d e)).hom).mp
  simp only [Functor.mapIso_hom]
  rw [refinementTensor_local_recovery]
  have hk := tensorDescentIso_local cover d e (r j)
  dsimp only [tensorLocalIso, Iso.trans_hom, Iso.symm_hom, Line.tensorIso] at hk
  have ht := Line.restrictionInclusion_tensor_transport (hV j)
    ((lineDescentFunctor cover).obj d) ((lineDescentFunctor cover).obj e)
    ((lineDescentFunctor cover).obj (tensorLineData cover d e))
    (d.obj.localLine d.property (r j)) (e.obj.localLine e.property (r j))
    (tensorDescentIso cover d e) (d.obj.lineRecovery cover d.property (r j))
    (e.obj.lineRecovery cover e.property (r j))
    ((tensorLineData cover d e).obj.lineRecovery cover (tensorLineData cover d e).property (r j)) hk
  rw [refinementLocalIso_hom, refinementLocalIso_hom, refinementLocalIso_hom]
  simpa only [Category.assoc] using ht.symm
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
open BandScalarSheaf.NativeOpenActionData (pullback_cover)
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ y : Y, ∃ i, y ∈ U i)
    (f : ScalarMap O R) (d e : LineData O U)
def pullbackTensorDescent :
    (lineDescentFunctor (pullback_cover cover f)).obj (pullbackLineData cover f (tensorLineData cover d e)) ≅
    (lineDescentFunctor (pullback_cover cover f)).obj (tensorLineData (pullback_cover cover f)
      (pullbackLineData cover f d) (pullbackLineData cover f e)) :=
  (pullbackDescentIso cover f (tensorLineData cover d e)).symm ≪≫
    ((lineDescentFunctor cover).obj (tensorLineData cover d e)).pullbackIso f
      (tensorDescentIso cover d e).symm ≪≫
    ((lineDescentFunctor cover).obj d).pullbackTensor ((lineDescentFunctor cover).obj e) f ≪≫
    (((lineDescentFunctor cover).obj d).pullback f).tensorIso
      (((lineDescentFunctor cover).obj e).pullback f)
      (pullbackDescentIso cover f d) (pullbackDescentIso cover f e) ≪≫
    tensorDescentIso (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)
def pullbackTensorData :
    pullbackLineData cover f (tensorLineData cover d e) ≅
    tensorLineData (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e) :=
  (lineDescentFullyFaithful (pullback_cover cover f)).preimageIso (pullbackTensorDescent cover f d e)
theorem pullbackTensorData_descent :
    (lineDescentFunctor (pullback_cover cover f)).map (pullbackTensorData cover f d e).hom =
      (pullbackTensorDescent cover f d e).hom :=
  (lineDescentFullyFaithful (pullback_cover cover f)).map_preimage _
theorem pullbackTensorData_coherence :
    (((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e)).pullbackMap f
        (tensorDescentIso cover d e).hom ≫
      (pullbackDescentIso cover f (tensorLineData cover d e)).hom ≫
      (lineDescentFunctor (pullback_cover cover f)).map (pullbackTensorData cover f d e).hom =
    (((lineDescentFunctor cover).obj d).pullbackTensor ((lineDescentFunctor cover).obj e) f).hom ≫
      (((lineDescentFunctor cover).obj d).pullback f).tensorMap
        (((lineDescentFunctor cover).obj e).pullback f)
        (pullbackDescentIso cover f d).hom (pullbackDescentIso cover f e).hom ≫
      (tensorDescentIso (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom := by
  rw [pullbackTensorData_descent]
  dsimp only [pullbackTensorDescent, Iso.trans_hom, Iso.symm_hom, Line.pullbackIso, Line.tensorIso]
  simp only [Iso.hom_inv_id_assoc]
  rw [← Category.assoc, ← Line.pullbackMap_comp, Iso.hom_inv_id, Line.pullbackMap_id, Category.id_comp]
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {ι : Type u} {U : ι → Opens X}
    (cover : ∀ x : X, ∃ i, x ∈ U i)
def tensorDataFunctor : LineData O U × LineData O U ⥤ LineData O U where
  obj p := tensorLineData cover p.1 p.2
  map a := tensorLineDataMap cover a.1 a.2
  map_id p := by apply ObjectProperty.hom_ext; exact tensorDataMap_id cover p.1 p.2
  map_comp a b := by apply ObjectProperty.hom_ext; exact tensorDataMap_comp cover a.1 a.2 b.1 b.2
def tensorDescentNatIso :
    (lineDescentFunctor cover).prod (lineDescentFunctor cover) ⋙ Line.tensorFunctor O ≅
      tensorDataFunctor cover ⋙ lineDescentFunctor cover :=
  NatIso.ofComponents (fun p => tensorDescentIso cover p.1 p.2)
    (fun a => tensorDescentIso_naturality cover a.1 a.2)
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ y : Y, ∃ i, y ∈ U i) (f : ScalarMap O R)
def pullbackTensorDataNatIso :
    tensorDataFunctor cover ⋙ pullbackDataFunctor cover f ≅
      (pullbackDataFunctor cover f).prod (pullbackDataFunctor cover f) ⋙ tensorDataFunctor (pullback_cover cover f) :=
  ((lineDescentFullyFaithful (pullback_cover cover f)).whiskeringRight (LineData O U × LineData O U)).preimageIso
    (tensorPullbackRecovery (lineDescentFunctor cover) (lineDescentFunctor (pullback_cover cover f))
      (pullbackDataFunctor cover f) (Line.pullbackFunctor f)
      (tensorDataFunctor cover) (tensorDataFunctor (pullback_cover cover f))
      (Line.tensorFunctor O) (Line.tensorFunctor R)
      (tensorDescentNatIso cover) (tensorDescentNatIso (pullback_cover cover f))
      (pullbackDescentNatIso cover f) (Line.pullbackTensorNatIso O f))

theorem pullbackTensorDataNatIso_app (d e : LineData O U) :
    (pullbackTensorDataNatIso cover f).app (d,e) = pullbackTensorData cover f d e := by
  apply Iso.ext
  rfl
theorem pullbackTensorData_naturality {d e d' e' : LineData O U} (a : d ⟶ d') (b : e ⟶ e') :
    (pullbackDataFunctor cover f).map (tensorLineDataMap cover a b) ≫ (pullbackTensorData cover f d' e').hom =
      (pullbackTensorData cover f d e).hom ≫
        tensorLineDataMap (pullback_cover cover f) ((pullbackDataFunctor cover f).map a)
          ((pullbackDataFunctor cover f).map b) := by
  have h := (pullbackTensorDataNatIso cover f).hom.naturality (show (d,e) ⟶ (d',e') from (a,b))
  change (pullbackDataFunctor cover f).map (tensorLineDataMap cover a b) ≫
      ((pullbackTensorDataNatIso cover f).app (d',e')).hom =
    ((pullbackTensorDataNatIso cover f).app (d,e)).hom ≫
      tensorLineDataMap (pullback_cover cover f) ((pullbackDataFunctor cover f).map a)
        ((pullbackDataFunctor cover f).map b) at h
  rw [pullbackTensorDataNatIso_app, pullbackTensorDataNatIso_app] at h
  exact h
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ y : Y, ∃ i, y ∈ U i)
    (f : ScalarMap O R) (d e : LineData O U)
theorem pullbackTensorData_pair (W : Opens Y)
    (s : ((lineDescentFunctor cover).obj d).Sections W)
    (t : ((lineDescentFunctor cover).obj e).Sections W) :
    ((((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e)).pullbackMap f
        (tensorDescentIso cover d e).hom ≫
      (pullbackDescentIso cover f (tensorLineData cover d e)).hom ≫
      (lineDescentFunctor (pullback_cover cover f)).map (pullbackTensorData cover f d e).hom).hom.app (op (f.pre W))
      ((((lineDescentFunctor cover).obj d).tensor ((lineDescentFunctor cover).obj e)).pullbackSection f W
        (((lineDescentFunctor cover).obj d).tensorPair ((lineDescentFunctor cover).obj e) W s t)) =
    ((((lineDescentFunctor cover).obj d).pullback f).tensorMap
        (((lineDescentFunctor cover).obj e).pullback f)
        (pullbackDescentIso cover f d).hom (pullbackDescentIso cover f e).hom ≫
      (tensorDescentIso (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom).hom.app (op (f.pre W))
      ((((lineDescentFunctor cover).obj d).pullback f).tensorPair
        (((lineDescentFunctor cover).obj e).pullback f) (f.pre W)
        (((lineDescentFunctor cover).obj d).pullbackSection f W s)
        (((lineDescentFunctor cover).obj e).pullbackSection f W t)) := by
  rw [pullbackTensorData_coherence]
  exact congrArg (fun q =>
    ((((lineDescentFunctor cover).obj d).pullback f).tensorMap
        (((lineDescentFunctor cover).obj e).pullback f)
        (pullbackDescentIso cover f d).hom (pullbackDescentIso cover f e).hom ≫
      (tensorDescentIso (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom).hom.app (op (f.pre W)) q)
    (((lineDescentFunctor cover).obj d).pullbackTensor_pair ((lineDescentFunctor cover).obj e) f W s t)
end BandScalarSheaf.NativeOpenActionData
namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {i : Z ⟶ Y} {j : T ⟶ X}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (f : ScalarMap O R) (g : ScalarMap (BandScalarSheaf.onOpen hi O) (BandScalarSheaf.onOpen hj R))
    (h : (ScalarMap.openEmbedding hi O).comp g = f.comp (ScalarMap.openEmbedding hj R))
    (L M : Line O)
theorem openSquareBaseChange_tensor :
    (openSquareBaseChange hi hj f g h (L.tensor M)).hom ≫
      ((L.tensor M).onOpen hi).pullbackMap g (L.tensorOnOpenIso M hi).inv ≫
      ((L.onOpen hi).pullbackTensor (M.onOpen hi) g).hom =
    (onOpenFunctor hj).map (L.pullbackTensor M f).hom ≫
      ((L.pullback f).tensorOnOpenIso (M.pullback f) hj).inv ≫
      ((L.pullback f).onOpen hj).tensorMap ((M.pullback f).onOpen hj)
        (openSquareBaseChange hi hj f g h L).hom (openSquareBaseChange hi hj f g h M).hom := by
  let p := ((L.onOpen hi).tensor (M.onOpen hi)).pullbackIso g (L.tensorOnOpenIso M hi)
  let q := (onOpenFunctor hj).mapIso (L.pullbackTensor M f)
  let k := (L.pullback f).tensorOnOpenIso (M.pullback f) hj
  let a := p ≪≫ (openSquareBaseChange hi hj f g h (L.tensor M)).symm ≪≫ q ≪≫ k.symm
  let b := (L.onOpen hi).pullbackTensor (M.onOpen hi) g ≪≫
    ((L.onOpen hi).pullback g).tensorIso ((M.onOpen hi).pullback g)
      (openSquareBaseChange hi hj f g h L).symm (openSquareBaseChange hi hj f g h M).symm
  have he : a = b := Iso.ext (openSquareBaseChange_tensor_inv hi hj f g h L M)
  have hv := congrArg Iso.inv he
  have hp := congrArg (fun z => q.hom ≫ k.inv ≫ z ≫ ((L.onOpen hi).pullbackTensor (M.onOpen hi) g).hom) hv
  dsimp only [a, b, Iso.trans_inv, Iso.symm_inv, tensorIso] at hp
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at hp
  exact hp
end BandLine.Line

namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {i : Z ⟶ Y} {j : T ⟶ X}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (f : ScalarMap O R) (g : ScalarMap (BandScalarSheaf.onOpen hi O) (BandScalarSheaf.onOpen hj R))
    (h : (ScalarMap.openEmbedding hi O).comp g = f.comp (ScalarMap.openEmbedding hj R))
    (L M G : Line O) (A B : Line (BandScalarSheaf.onOpen hi O))
    (k : L.tensor M ≅ G) (a : L.onOpen hi ≅ A) (b : M.onOpen hi ≅ B) (c : G.onOpen hi ≅ A.tensor B)
    (hk : (onOpenFunctor hi).map k.hom ≫ c.hom = (L.tensorOnOpenIso M hi).inv ≫
      (L.onOpen hi).tensorMap (M.onOpen hi) a.hom b.hom)
include hk in
theorem openSquareBaseChange_tensor_transport :
    (onOpenFunctor hj).map ((pullbackFunctor f).map k.hom) ≫ (openSquareBaseChange hi hj f g h G).hom ≫
      (pullbackFunctor g).map c.hom ≫ (A.pullbackTensor B g).hom =
    (onOpenFunctor hj).map (L.pullbackTensor M f).hom ≫ ((L.pullback f).tensorOnOpenIso (M.pullback f) hj).inv ≫
      ((L.pullback f).onOpen hj).tensorMap ((M.pullback f).onOpen hj)
        ((openSquareBaseChange hi hj f g h L).hom ≫ (pullbackFunctor g).map a.hom)
        ((openSquareBaseChange hi hj f g h M).hom ≫ (pullbackFunctor g).map b.hom) := by
  have hn := (openSquareBaseChangeNatIso hi hj f g h).hom.naturality k.hom
  change (onOpenFunctor hj).map ((pullbackFunctor f).map k.hom) ≫ (openSquareBaseChange hi hj f g h G).hom =
    (openSquareBaseChange hi hj f g h (L.tensor M)).hom ≫ (pullbackFunctor g).map ((onOpenFunctor hi).map k.hom) at hn
  rw [← Category.assoc ((onOpenFunctor hj).map ((pullbackFunctor f).map k.hom)) _ _, hn]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, hk, Functor.map_comp]
  simp only [Category.assoc]
  have ht := (L.onOpen hi).pullbackTensor_naturality (M.onOpen hi) g a.hom b.hom
  change (pullbackFunctor g).map ((L.onOpen hi).tensorMap (M.onOpen hi) a.hom b.hom) ≫
    (A.pullbackTensor B g).hom = _ at ht
  rw [ht, tensorMap_comp]
  have hs := congrArg (fun z => z ≫ ((L.onOpen hi).pullback g).tensorMap ((M.onOpen hi).pullback g)
    ((pullbackFunctor g).map a.hom) ((pullbackFunctor g).map b.hom))
    (openSquareBaseChange_tensor hi hj f g h L M)
  simpa only [Category.assoc, pullbackFunctor] using hs
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {ι : Type u} {U : ι → Opens Y} (cover : ∀ y : Y, ∃ i, y ∈ U i)
    (f : ScalarMap O R) (d e : LineData O U) (j : ι)
theorem pullbackTensorData_local_square :
    (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
        ((Line.pullbackFunctor f).map (tensorDescentIso cover d e).hom) ≫
      (pullbackLocalIso cover f (tensorLineData cover d e) j).hom ≫
      (pullbackTensorData cover f d e).hom.hom.localMap j =
    (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
        (((lineDescentFunctor cover).obj d).pullbackTensor ((lineDescentFunctor cover).obj e) f).hom ≫
      (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
        ((((lineDescentFunctor cover).obj d).pullback f).tensorMap (((lineDescentFunctor cover).obj e).pullback f)
          (pullbackDescentIso cover f d).hom (pullbackDescentIso cover f e).hom) ≫
      (tensorLocalIso (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e) j).hom := by
  have hc := congrArg (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
    (pullbackTensorData_coherence cover f d e)
  simp only [Functor.map_comp] at hc
  have hr := lineRecovery_naturality (pullback_cover cover f) (pullbackTensorData cover f d e).hom j
  have ht := tensorDescentIso_local (pullback_cover cover f) (pullbackLineData cover f d)
    (pullbackLineData cover f e) j
  have hq := pullbackDescentIso_local cover f (tensorLineData cover d e) j
  have hh := congrArg (fun a => a ≫
    ((tensorLineData (pullback_cover cover f) (pullbackLineData cover f d) (pullbackLineData cover f e)).obj.lineRecovery
      (pullback_cover cover f) (tensorLineData (pullback_cover cover f) (pullbackLineData cover f d)
        (pullbackLineData cover f e)).property j).hom) hc
  dsimp only [Line.onOpenFunctor] at hh
  simp only [Category.assoc] at hh
  rw [hr] at hh
  have hq' := congrArg (fun a => (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
    ((Line.pullbackFunctor f).map (tensorDescentIso cover d e).hom) ≫ a ≫
      (localLineFunctor j).map (pullbackTensorData cover f d e).hom) hq
  have ht' := congrArg (fun a => (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
    (((lineDescentFunctor cover).obj d).pullbackTensor ((lineDescentFunctor cover).obj e) f).hom ≫
    (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
      ((((lineDescentFunctor cover).obj d).pullback f).tensorMap (((lineDescentFunctor cover).obj e).pullback f)
        (pullbackDescentIso cover f d).hom (pullbackDescentIso cover f e).hom) ≫ a) ht
  simp only [Category.assoc] at hq' ht'
  exact hq'.symm.trans (hh.trans ht')

theorem pullbackTensorData_local_recovery :
    (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
        ((Line.pullbackFunctor f).map (tensorDescentIso cover d e).hom) ≫
      (pullbackLocalIso cover f (tensorLineData cover d e) j).hom ≫
      (pullbackTensorData cover f d e).hom.hom.localMap j =
    (Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
        (((lineDescentFunctor cover).obj d).pullbackTensor ((lineDescentFunctor cover).obj e) f).hom ≫
      ((((lineDescentFunctor cover).obj d).pullback f).tensorOnOpenIso
        (((lineDescentFunctor cover).obj e).pullback f) (f.pre (U j)).isOpenEmbedding).inv ≫
      ((((lineDescentFunctor cover).obj d).pullback f).onOpen (f.pre (U j)).isOpenEmbedding).tensorMap
        ((((lineDescentFunctor cover).obj e).pullback f).onOpen (f.pre (U j)).isOpenEmbedding)
        (pullbackLocalIso cover f d j).hom (pullbackLocalIso cover f e j).hom := by
  rw [pullbackTensorData_local_square]
  dsimp only [tensorLocalIso, Iso.trans_hom, Iso.symm_hom, Line.tensorIso]
  rw [← Category.assoc ((Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).map
    ((((lineDescentFunctor cover).obj d).pullback f).tensorMap (((lineDescentFunctor cover).obj e).pullback f)
      (pullbackDescentIso cover f d).hom (pullbackDescentIso cover f e).hom)) _ _,
    Line.tensorOnOpenIso_inv_naturality]
  simp only [Category.assoc]
  erw [← Line.tensorMap_comp]
  dsimp only [Line.onOpenFunctor]
  erw [pullbackDescentIso_local cover f d j, pullbackDescentIso_local cover f e j]
theorem pullbackLocalIso_hom :
    (pullbackLocalIso cover f d j).hom =
      (Line.openSquareBaseChange (U j).isOpenEmbedding (f.pre (U j)).isOpenEmbedding f (f.onOpen (U j))
        (f.onOpen_square (U j)) ((lineDescentFunctor cover).obj d)).hom ≫
      (Line.pullbackFunctor (f.onOpen (U j))).map (d.obj.lineRecovery cover d.property j).hom := rfl

theorem pullbackTensorData_local :
    (pullbackTensorData cover f d e).hom.hom.localMap j =
      ((d.obj.localLine d.property j).pullbackTensor (e.obj.localLine e.property j) (f.onOpen (U j))).hom := by
  apply (cancel_epi (pullbackLocalIso cover f (tensorLineData cover d e) j).hom).mp
  apply (cancel_epi ((Line.onOpenFunctor (f.pre (U j)).isOpenEmbedding).mapIso
    ((Line.pullbackFunctor f).mapIso (tensorDescentIso cover d e))).hom).mp
  simp only [Functor.mapIso_hom]
  rw [pullbackTensorData_local_recovery]
  have hk := tensorDescentIso_local cover d e j
  dsimp only [tensorLocalIso, Iso.trans_hom, Iso.symm_hom, Line.tensorIso] at hk
  have ht := Line.openSquareBaseChange_tensor_transport (U j).isOpenEmbedding (f.pre (U j)).isOpenEmbedding
    f (f.onOpen (U j)) (f.onOpen_square (U j))
    ((lineDescentFunctor cover).obj d) ((lineDescentFunctor cover).obj e)
    ((lineDescentFunctor cover).obj (tensorLineData cover d e))
    (d.obj.localLine d.property j) (e.obj.localLine e.property j)
    (tensorDescentIso cover d e) (d.obj.lineRecovery cover d.property j) (e.obj.lineRecovery cover e.property j)
    ((tensorLineData cover d e).obj.lineRecovery cover (tensorLineData cover d e).property j) hk
  rw [pullbackLocalIso_hom, pullbackLocalIso_hom, pullbackLocalIso_hom]
  simpa only [Category.assoc] using ht.symm
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.Semilinear
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {f g : ScalarMap O R} {L : Action.{u,u,u} O} {M N : Action.{u,u,u} R}
def castScalar (h : f = g) (v : Semilinear f L M) : Semilinear g L M := h ▸ v
theorem castScalar_postcomp (h : f = g) (v : Semilinear f L M) (a : M ⟶ N) :
    (castScalar h v).postcomp a = castScalar h (v.postcomp a) := by cases h; rfl
end BandScalarSheaf.Semilinear
namespace BandLine.Line
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} (L : Line O)
theorem pullUnit_eq {f g : ScalarMap O R} (h : f = g) :
    (L.pullUnit f).postcomp (eqToIso (congrArg L.pullback h)).hom =
      Semilinear.castScalar h.symm (L.pullUnit g) := by cases h; rfl
theorem pullbackComp_unit (f : ScalarMap O R) (g : ScalarMap R S) :
    ((L.pullUnit f).comp ((L.pullback f).pullUnit g)).postcomp (L.pullbackComp f g).hom =
      L.pullUnit (f.comp g) := by
  apply Semilinear.ext
  exact L.pullbackCompMap_section f g
theorem pullbackComp_inv_unit (f : ScalarMap O R) (g : ScalarMap R S) :
    (L.pullUnit (f.comp g)).postcomp (L.pullbackComp f g).inv =
      (L.pullUnit f).comp ((L.pullback f).pullUnit g) := by
  apply Semilinear.ext
  exact L.pullbackCompInv_section f g
end BandLine.Line
namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T} (L : Line O)
    (a : ScalarMap O R) (b : ScalarMap R Q) (f : ScalarMap O S) (g : ScalarMap S Q)
    (h : a.comp b = f.comp g)
/-- Compare two scalar factorizations of the same geometric map. -/
def pullbackSquare : (L.pullback a).pullback b ≅ (L.pullback f).pullback g :=
  L.pullbackComp a b ≪≫ eqToIso (congrArg L.pullback h) ≪≫ (L.pullbackComp f g).symm
theorem pullbackSquare_unit :
    ((L.pullUnit a).comp ((L.pullback a).pullUnit b)).postcomp (L.pullbackSquare a b f g h).hom =
      Semilinear.castScalar h.symm ((L.pullUnit f).comp ((L.pullback f).pullUnit g)) := by
  change (((((L.pullUnit a).comp ((L.pullback a).pullUnit b)).postcomp (L.pullbackComp a b).hom).postcomp
    (eqToIso (congrArg L.pullback h)).hom).postcomp (L.pullbackComp f g).inv) = _
  rw [pullbackComp_unit, L.pullUnit_eq h, Semilinear.castScalar_postcomp, pullbackComp_inv_unit]
end BandLine.Line

namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    (a : ScalarMap O R) (b : ScalarMap R Q) (f : ScalarMap O S) (g : ScalarMap S Q)
    (h : a.comp b = f.comp g)
def pullbackSquareNatIso : pullbackFunctor a ⋙ pullbackFunctor b ≅ pullbackFunctor f ⋙ pullbackFunctor g :=
  pullbackCompNatIso a b ≪≫ eqToIso (congrArg pullbackFunctor h) ≪≫ (pullbackCompNatIso f g).symm
theorem pullbackSquareNatIso_app (L : Line O) : (pullbackSquareNatIso a b f g h).app L = L.pullbackSquare a b f g h := by
  apply Iso.ext
  change (L.pullbackComp a b).hom ≫ (eqToHom (congrArg pullbackFunctor h)).app L ≫ (L.pullbackComp f g).inv =
    (L.pullbackComp a b).hom ≫ eqToHom (congrArg L.pullback h) ≫ (L.pullbackComp f g).inv
  rw [eqToHom_app]
theorem pullbackSquare_naturality {L M : Line O} (k : L ⟶ M) :
    (pullbackFunctor b).map ((pullbackFunctor a).map k) ≫ (M.pullbackSquare a b f g h).hom =
      (L.pullbackSquare a b f g h).hom ≫ (pullbackFunctor g).map ((pullbackFunctor f).map k) := by
  have hn := (pullbackSquareNatIso a b f g h).hom.naturality k
  change (pullbackFunctor b).map ((pullbackFunctor a).map k) ≫ ((pullbackSquareNatIso a b f g h).app M).hom =
    ((pullbackSquareNatIso a b f g h).app L).hom ≫ (pullbackFunctor g).map ((pullbackFunctor f).map k) at hn
  rw [pullbackSquareNatIso_app, pullbackSquareNatIso_app] at hn
  exact hn
end BandLine.Line
private theorem comparison_trans {C : Type u} [Category C] {A B D X Y Z : C}
    (e : A ≅ X) (f : B ≅ Y) (g : D ≅ Z) (h : X = Y) (k : Y = Z) :
    (e ≪≫ eqToIso h ≪≫ f.symm) ≪≫ (f ≪≫ eqToIso k ≪≫ g.symm) =
      e ≪≫ eqToIso (h.trans k) ≪≫ g.symm := by
  cases h
  cases k
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.assoc, Iso.inv_hom_id_assoc]
namespace BandLine.Line
variable {X Y Z T V : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T} {P : TopCat.Sheaf BandCat.{u} V}
    (L : Line O) (a : ScalarMap O R) (b : ScalarMap R Q) (f : ScalarMap O S) (g : ScalarMap S Q)
    (p : ScalarMap O P) (q : ScalarMap P Q) (h : a.comp b = f.comp g) (k : f.comp g = p.comp q)
/-- Pasting factorization comparisons does not depend on the intermediate factorization. -/
theorem pullbackSquare_trans :
    L.pullbackSquare a b f g h ≪≫ L.pullbackSquare f g p q k = L.pullbackSquare a b p q (h.trans k) :=
  comparison_trans (L.pullbackComp a b) (L.pullbackComp f g) (L.pullbackComp p q)
    (congrArg L.pullback h) (congrArg L.pullback k)
end BandLine.Line
namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (d : LineData O U) (j : κ)
theorem refinementPullbackLocal_eq :
    refinementPullbackLocal f V r hV d j =
      (d.obj.localLine d.property (r j)).pullbackSquare
        (ScalarMap.inclusion O (hV j)) (f.onOpen (V j)) (f.onOpen (U (r j)))
        (ScalarMap.inclusion R (f.pre_mono (hV j))) (f.onOpen_inclusion (hV j)) := rfl

theorem refinementPullbackLocal_unit :
    (((d.obj.localLine d.property (r j)).pullUnit (ScalarMap.inclusion O (hV j))).comp
      (((d.obj.localLine d.property (r j)).pullback (ScalarMap.inclusion O (hV j))).pullUnit
        (f.onOpen (V j)))).postcomp (refinementPullbackLocal f V r hV d j).hom =
    Semilinear.castScalar (f.onOpen_inclusion (hV j)).symm
      (((d.obj.localLine d.property (r j)).pullUnit (f.onOpen (U (r j)))).comp
        (((d.obj.localLine d.property (r j)).pullback (f.onOpen (U (r j)))).pullUnit
          (ScalarMap.inclusion R (f.pre_mono (hV j))))) :=
  (d.obj.localLine d.property (r j)).pullbackSquare_unit _ _ _ _ (f.onOpen_inclusion (hV j))
end BandScalarSheaf.NativeOpenActionData

namespace BandLine.Line
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z} (L M : Line O)
def pullbackTwiceTensor (f : ScalarMap O R) (g : ScalarMap R S) :
    ((L.tensor M).pullback f).pullback g ≅ ((L.pullback f).pullback g).tensor ((M.pullback f).pullback g) :=
  (pullbackFunctor g).mapIso (L.pullbackTensor M f) ≪≫ (L.pullback f).pullbackTensor (M.pullback f) g
theorem pullbackTwiceTensor_composition (f : ScalarMap O R) (g : ScalarMap R S) :
    L.pullbackTwiceTensor M f g ≪≫
      ((L.pullback f).pullback g).tensorIso ((M.pullback f).pullback g) (L.pullbackComp f g) (M.pullbackComp f g) =
      (L.tensor M).pullbackComp f g ≪≫ L.pullbackTensor M (f.comp g) := by
  apply Iso.ext
  exact L.pullbackTensor_composition M f g

theorem pullbackTensor_eq {f g : ScalarMap O R} (h : f = g) :
    eqToIso (congrArg (fun q => (L.tensor M).pullback q) h) ≪≫ L.pullbackTensor M g =
      L.pullbackTensor M f ≪≫ (L.pullback f).tensorIso (M.pullback f)
        (eqToIso (congrArg L.pullback h)) (eqToIso (congrArg M.pullback h)) := by
  cases h
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, tensorIso, tensorMap_id,
    Category.id_comp, Category.comp_id]
end BandLine.Line
namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    (L M : Line O) (a : ScalarMap O R) (b : ScalarMap R Q) (f : ScalarMap O S) (g : ScalarMap S Q)
    (h : a.comp b = f.comp g)
theorem pullbackSquare_tensor :
    ((L.tensor M).pullbackSquare a b f g h).hom ≫ (L.pullbackTwiceTensor M f g).hom =
      (L.pullbackTwiceTensor M a b).hom ≫
        ((L.pullback a).pullback b).tensorMap ((M.pullback a).pullback b)
          (L.pullbackSquare a b f g h).hom (M.pullbackSquare a b f g h).hom := by
  apply (cancel_mono (((L.pullback f).pullback g).tensorIso ((M.pullback f).pullback g)
    (L.pullbackComp f g) (M.pullbackComp f g)).hom).mp
  have hf := congrArg Iso.hom (L.pullbackTwiceTensor_composition M f g)
  have ha := congrArg Iso.hom (L.pullbackTwiceTensor_composition M a b)
  have he := congrArg Iso.hom (L.pullbackTensor_eq M h)
  simp only [Iso.trans_hom, tensorIso] at hf ha he
  simp only [Category.assoc, tensorIso]
  rw [hf, ← tensorMap_comp]
  dsimp only [pullbackSquare, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  rw [tensorMap_comp, ← Category.assoc (L.pullbackTwiceTensor M a b).hom, ha]
  simpa only [Category.assoc] using congrArg (fun k => ((L.tensor M).pullbackComp a b).hom ≫ k) he
end BandLine.Line

namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
    (d : LineData O U) (j : κ)
theorem refinementPullback_local_square :
    (Line.onOpenFunctor (f.pre (V j)).isOpenEmbedding).map
        ((Line.pullbackFunctor f).map (refinementDescentIso V r hV cover coverV d).hom) ≫
      (pullbackLocalIso coverV f (refinementLineData V r hV cover d) j).hom ≫
      (refinementPullback f V r hV cover coverV d).hom.hom.localMap j =
    (Line.onOpenFunctor (f.pre (V j)).isOpenEmbedding).map (pullbackDescentIso cover f d).hom ≫
      (refinementLocalIso (fun a => f.pre (V a)) r (fun a => f.pre_mono (hV a))
        (pullback_cover cover f) (pullbackLineData cover f d) j).hom := by
  have hc := congrArg (Line.onOpenFunctor (f.pre (V j)).isOpenEmbedding).map
    (refinementPullback_coherence f V r hV cover coverV d)
  simp only [Functor.map_comp] at hc
  have hr := lineRecovery_naturality (pullback_cover coverV f)
    (refinementPullback f V r hV cover coverV d).hom j
  have ht := refinementDescentIso_local (fun a => f.pre (V a)) r (fun a => f.pre_mono (hV a))
    (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d) j
  have hq := pullbackDescentIso_local coverV f (refinementLineData V r hV cover d) j
  have hh := congrArg (fun a => a ≫
    ((refinementLineData (fun a => f.pre (V a)) r (fun a => f.pre_mono (hV a))
      (pullback_cover cover f) (pullbackLineData cover f d)).obj.lineRecovery
      (pullback_cover coverV f) (refinementLineData (fun a => f.pre (V a)) r
        (fun a => f.pre_mono (hV a)) (pullback_cover cover f) (pullbackLineData cover f d)).property j).hom) hc
  dsimp only [Line.onOpenFunctor] at hh
  simp only [Category.assoc] at hh
  rw [hr] at hh
  have hq' := congrArg (fun a => (Line.onOpenFunctor (f.pre (V j)).isOpenEmbedding).map
    ((Line.pullbackFunctor f).map (refinementDescentIso V r hV cover coverV d).hom) ≫ a ≫
      (localLineFunctor j).map (refinementPullback f V r hV cover coverV d).hom) hq
  have ht' := congrArg (fun a => (Line.onOpenFunctor (f.pre (V j)).isOpenEmbedding).map
    (pullbackDescentIso cover f d).hom ≫ a) ht
  simp only [Category.assoc] at hq' ht'
  exact hq'.symm.trans (hh.trans ht')
end BandScalarSheaf.NativeOpenActionData
namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
    (d : LineData O U) (j : κ)
theorem refinementPullback_local_recovery :
    (Line.pullbackOpenBaseChange ((lineDescentFunctor cover).obj d) f (V j)).hom ≫
      (Line.pullbackFunctor (f.onOpen (V j))).map (refinementLocalIso V r hV cover d j).hom ≫
      (refinementPullback f V r hV cover coverV d).hom.hom.localMap j =
    (Line.restrictionInclusionIso (f.pre_mono (hV j)) (((lineDescentFunctor cover).obj d).pullback f)).hom ≫
      (Line.pullbackFunctor (ScalarMap.inclusion R (f.pre_mono (hV j)))).map
        (pullbackLocalIso cover f d (r j)).hom := by
  have hs := refinementPullback_local_square f V r hV cover coverV d j
  rw [pullbackLocalIso_hom, refinementLocalIso_hom] at hs
  have hn := (Line.pullbackOpenBaseChangeNatIso f (V j)).hom.naturality
    (refinementDescentIso V r hV cover coverV d).hom
  have hn' := (Line.restrictionInclusionNatIso (f.pre_mono (hV j))).hom.naturality
    (pullbackDescentIso cover f d).hom
  change (Line.onOpenFunctor (f.pre (V j)).isOpenEmbedding).map
      ((Line.pullbackFunctor f).map (refinementDescentIso V r hV cover coverV d).hom) ≫
      (Line.pullbackOpenBaseChange ((lineDescentFunctor coverV).obj (refinementLineData V r hV cover d)) f (V j)).hom =
    (Line.pullbackOpenBaseChange ((lineDescentFunctor cover).obj d) f (V j)).hom ≫
      (Line.pullbackFunctor (f.onOpen (V j))).map
        ((Line.onOpenFunctor (V j).isOpenEmbedding).map (refinementDescentIso V r hV cover coverV d).hom) at hn
  change (Line.onOpenFunctor (f.pre (V j)).isOpenEmbedding).map (pullbackDescentIso cover f d).hom ≫
      (Line.restrictionInclusionIso (f.pre_mono (hV j))
        ((lineDescentFunctor (pullback_cover cover f)).obj (pullbackLineData cover f d))).hom =
    (Line.restrictionInclusionIso (f.pre_mono (hV j)) (((lineDescentFunctor cover).obj d).pullback f)).hom ≫
      (Line.pullbackFunctor (ScalarMap.inclusion R (f.pre_mono (hV j)))).map
        ((Line.onOpenFunctor (f.pre (U (r j))).isOpenEmbedding).map (pullbackDescentIso cover f d).hom) at hn'
  change _ = _ at hs
  simp only [Category.assoc] at hs
  erw [← Category.assoc _ (Line.pullbackOpenBaseChange
    ((lineDescentFunctor coverV).obj (refinementLineData V r hV cover d)) f (V j)).hom, hn] at hs
  simp only [Category.assoc] at hs
  rw [← Functor.map_comp_assoc] at hs
  erw [refinementDescentIso_local] at hs
  rw [← Category.assoc ((Line.onOpenFunctor (f.pre (V j)).isOpenEmbedding).map
    (pullbackDescentIso cover f d).hom), hn'] at hs
  simp only [Category.assoc] at hs
  rw [← Functor.map_comp] at hs
  erw [pullbackDescentIso_local cover f d (r j)] at hs
  exact hs
end BandScalarSheaf.NativeOpenActionData

namespace BandLine.Line
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z}
    (L : Line O) {a b : ScalarMap O R} (h : a = b) (c : ScalarMap R S)
theorem pullbackComp_eq :
    (pullbackFunctor c).mapIso (eqToIso (congrArg L.pullback h)) ≪≫ L.pullbackComp b c =
      L.pullbackComp a c ≪≫ eqToIso (congrArg L.pullback (congrArg (fun q => q.comp c) h)) := by
  cases h
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Functor.mapIso_hom,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
end BandLine.Line
namespace BandLine.Line
variable {X Y Z T W : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T} {P : TopCat.Sheaf BandCat.{u} W}
    (L : Line O) (a : ScalarMap O R) (b : ScalarMap R Q) (f : ScalarMap O S) (g : ScalarMap S Q)
    (h : a.comp b = f.comp g) (c : ScalarMap Q P)
def pullbackThreeComp : ((L.pullback a).pullback b).pullback c ≅ L.pullback ((a.comp b).comp c) :=
  (pullbackFunctor c).mapIso (L.pullbackComp a b) ≪≫ L.pullbackComp (a.comp b) c

/-- Extending a scalar square commutes with the threefold composition comparison. -/
theorem pullbackSquare_whisker :
    (pullbackFunctor c).mapIso (L.pullbackSquare a b f g h) ≪≫ L.pullbackThreeComp f g c =
      L.pullbackThreeComp a b c ≪≫ eqToIso (congrArg L.pullback (congrArg (fun q => q.comp c) h)) := by
  apply Iso.ext
  have he := congrArg Iso.hom (L.pullbackComp_eq h c)
  simp only [Iso.trans_hom, Functor.mapIso_hom] at he
  dsimp only [pullbackSquare, pullbackThreeComp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_map_assoc]
  rw [he]
end BandLine.Line
namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    (L : Line O) (a : ScalarMap O R) (b : ScalarMap R S) (c : ScalarMap S Q)
theorem pullbackThreeComp_right :
    L.pullbackThreeComp a b c = (L.pullback a).pullbackComp b c ≪≫ L.pullbackComp a (b.comp c) := by
  apply Iso.ext
  exact L.pullback_composition_coherence a b c
end BandLine.Line
namespace BandLine.Line
variable {X Y Z : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {S : TopCat.Sheaf BandCat.{u} Z}
    (L : Line O) (a : ScalarMap O R) {b c : ScalarMap R S} (h : b = c)
theorem pullbackComp_eq_right :
    eqToIso (congrArg (L.pullback a).pullback h) ≪≫ L.pullbackComp a c =
      L.pullbackComp a b ≪≫ eqToIso (congrArg L.pullback (congrArg (fun q => a.comp q) h)) := by
  cases h
  apply Iso.ext
  simp only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp, Category.comp_id]
end BandLine.Line
namespace BandLine.Line
variable {X Y Z T W : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T} {P : TopCat.Sheaf BandCat.{u} W}
    (L : Line O) (a : ScalarMap O R) (b : ScalarMap R S) (c : ScalarMap S P)
    (f : ScalarMap R Q) (g : ScalarMap Q P) (h : b.comp c = f.comp g)
/-- Precomposing a scalar square gives the same comparison after threefold contraction. -/
theorem pullbackSquare_prewhisker :
    (L.pullback a).pullbackSquare b c f g h ≪≫ L.pullbackThreeComp a f g =
      L.pullbackThreeComp a b c ≪≫ eqToIso (congrArg L.pullback (congrArg (fun q => a.comp q) h)) := by
  rw [pullbackThreeComp_right, pullbackThreeComp_right]
  apply Iso.ext
  have he := congrArg Iso.hom (L.pullbackComp_eq_right a h)
  simp only [Iso.trans_hom] at he
  dsimp only [pullbackSquare, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [he]
end BandLine.Line

private theorem restrictionCancel {C D : Type u} [Category C] [Category D]
    (P : C ⥤ C) (F G : C ⥤ D) (k : P ≅ 𝟭 C) (e : G ≅ F) :
    ((Functor.isoWhiskerRight k F).symm ≪≫ Functor.isoWhiskerLeft P e.symm) ≪≫
      Functor.isoWhiskerRight k G = e.symm := by
  rw [Iso.trans_assoc, Functor.isoWhiskerLeft_trans_isoWhiskerRight]
  simp only [← Iso.trans_assoc, Iso.symm_self_id, Iso.refl_trans]
  rfl
namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    (f : ScalarMap O R)
theorem pullbackCompNatIso_left_identity :
    pullbackCompNatIso (ScalarMap.id O) f = Functor.isoWhiskerRight (pullbackIdNatIso (O := O)) (pullbackFunctor f) := by
  apply Iso.ext
  apply NatTrans.ext
  funext L
  exact (L.pullback_left_identity f).symm
end BandLine.Line
namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U V : Opens X} (h : V ≤ U)
def restrictionInclusionCanonical :
    onOpenFunctor (O := O) V.isOpenEmbedding ≅
      onOpenFunctor U.isOpenEmbedding ⋙ pullbackFunctor (ScalarMap.inclusion O h) :=
  (pullbackOpenNatIso (O := O) V.isOpenEmbedding).symm ≪≫
    eqToIso (congrArg pullbackFunctor (ScalarMap.inclusion_square O h).symm) ≪≫
    (pullbackCompNatIso (ScalarMap.openEmbedding U.isOpenEmbedding O) (ScalarMap.inclusion O h)).symm ≪≫
    Functor.isoWhiskerRight (pullbackOpenNatIso (O := O) U.isOpenEmbedding)
      (pullbackFunctor (ScalarMap.inclusion O h))
theorem restrictionInclusionNatIso_eq : restrictionInclusionNatIso (O := O) h = restrictionInclusionCanonical h := by
  dsimp only [restrictionInclusionNatIso, openSquareBaseChangeNatIso, restrictionInclusionCanonical]
  rw [pullbackCompNatIso_left_identity]
  rw [← Iso.trans_assoc _ (Functor.isoWhiskerLeft (pullbackFunctor (ScalarMap.id O))
    (pullbackOpenNatIso (O := O) V.isOpenEmbedding).symm)]
  rw [← Iso.trans_assoc]
  rw [restrictionCancel]
end BandLine.Line


namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    (L : Line O) (a : ScalarMap O R) (b : ScalarMap R Q) (f : ScalarMap O S) (g : ScalarMap S Q)
    (h : a.comp b = f.comp g)
theorem pullbackSquare_comp :
    (L.pullbackSquare a b f g h).hom ≫ (L.pullbackComp f g).hom =
      (L.pullbackComp a b).hom ≫ eqToHom (congrArg L.pullback h) := by
  dsimp only [pullbackSquare, Iso.trans_hom, Iso.symm_hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, eqToIso.hom]
end BandLine.Line
namespace BandLine.Line
variable {X₀ X₁ X₂ X₃ X₄ X₅ : TopCat.{u}}
    {O₀ : TopCat.Sheaf BandCat.{u} X₀} {O₁ : TopCat.Sheaf BandCat.{u} X₁}
    {O₂ : TopCat.Sheaf BandCat.{u} X₂} {O₃ : TopCat.Sheaf BandCat.{u} X₃}
    {O₄ : TopCat.Sheaf BandCat.{u} X₄} {O₅ : TopCat.Sheaf BandCat.{u} X₅}
    (L : Line O₀) (x : ScalarMap O₀ O₁) (y : ScalarMap O₁ O₂) (v : ScalarMap O₀ O₂)
    (a : ScalarMap O₀ O₃) (z : ScalarMap O₃ O₄) (w : ScalarMap O₄ O₅) (v' : ScalarMap O₃ O₅)
    (b : ScalarMap O₁ O₄) (c : ScalarMap O₂ O₅)
    (hp : x.comp b = a.comp z) (hq : y.comp c = b.comp w)
    (hv : x.comp y = v) (hv' : z.comp w = v') (ho : v.comp c = a.comp v')
theorem pullbackSquare_pasting :
    (pullbackFunctor c).map ((L.pullbackComp x y).hom ≫ eqToHom (congrArg L.pullback hv)) ≫
      (L.pullbackSquare v c a v' ho).hom =
    ((L.pullback x).pullbackSquare y c b w hq).hom ≫
      (pullbackFunctor w).map (L.pullbackSquare x b a z hp).hom ≫
      ((L.pullback a).pullbackComp z w).hom ≫ eqToHom (congrArg (L.pullback a).pullback hv') := by
  apply (cancel_mono (L.pullbackComp a v').hom).mp
  have hc := congrArg Iso.hom (L.pullbackComp_eq hv c)
  have hvright := congrArg Iso.hom (L.pullbackComp_eq_right a hv')
  have ht := congrArg Iso.hom (L.pullbackThreeComp_right a z w)
  have hw := congrArg Iso.hom (L.pullbackSquare_whisker x b a z hp w)
  have hpre := congrArg Iso.hom (L.pullbackSquare_prewhisker x y c b w hq)
  simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom] at hc hvright ht hw hpre
  simp only [Functor.map_comp, Category.assoc]
  rw [pullbackSquare_comp, hvright]
  rw [← Category.assoc ((L.pullback a).pullbackComp z w).hom, ← ht]
  rw [← Category.assoc ((pullbackFunctor w).map (L.pullbackSquare x b a z hp).hom), hw]
  simp only [Category.assoc]
  rw [← Category.assoc ((L.pullback x).pullbackSquare y c b w hq).hom, hpre]
  rw [← Category.assoc ((pullbackFunctor c).map (eqToHom (congrArg L.pullback hv))), hc]
  simp only [Category.assoc]
  change _ = (L.pullbackThreeComp x y c).hom ≫ _
  dsimp only [pullbackThreeComp, Iso.trans_hom, Functor.mapIso_hom]
  simp only [Category.assoc, eqToHom_trans]
end BandLine.Line

namespace BandLine.Line
variable {X₀ X₁ X₂ X₃ X₄ X₅ : TopCat.{u}}
    {O₀ : TopCat.Sheaf BandCat.{u} X₀} {O₁ : TopCat.Sheaf BandCat.{u} X₁}
    {O₂ : TopCat.Sheaf BandCat.{u} X₂} {O₃ : TopCat.Sheaf BandCat.{u} X₃}
    {O₄ : TopCat.Sheaf BandCat.{u} X₄} {O₅ : TopCat.Sheaf BandCat.{u} X₅}
    (x : ScalarMap O₀ O₁) (y : ScalarMap O₁ O₂) (v : ScalarMap O₀ O₂)
    (a : ScalarMap O₀ O₃) (z : ScalarMap O₃ O₄) (w : ScalarMap O₄ O₅) (v' : ScalarMap O₃ O₅)
    (b : ScalarMap O₁ O₄) (c : ScalarMap O₂ O₅)
    (hp : x.comp b = a.comp z) (hq : y.comp c = b.comp w)
    (hv : x.comp y = v) (hv' : z.comp w = v') (ho : v.comp c = a.comp v')

theorem pullbackSquare_pastingNatIso :
    Functor.isoWhiskerRight
      (pullbackCompNatIso x y ≪≫ eqToIso (congrArg pullbackFunctor hv)) (pullbackFunctor c) ≪≫
      pullbackSquareNatIso v c a v' ho =
    Functor.isoWhiskerLeft (pullbackFunctor x) (pullbackSquareNatIso y c b w hq) ≪≫
      Functor.isoWhiskerRight (pullbackSquareNatIso x b a z hp) (pullbackFunctor w) ≪≫
      Functor.isoWhiskerLeft (pullbackFunctor a)
        (pullbackCompNatIso z w ≪≫ eqToIso (congrArg pullbackFunctor hv')) := by
  rw [Functor.isoWhiskerLeft_trans]
  apply Iso.ext
  apply NatTrans.ext
  funext L
  have hh := L.pullbackSquare_pasting x y v a z w v' b c hp hq hv hv' ho
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, eqToIso.hom, eqToHom_app]
  change (pullbackFunctor c).map ((L.pullbackComp x y).hom ≫ eqToHom (congrArg L.pullback hv)) ≫
      ((pullbackSquareNatIso v c a v' ho).app L).hom =
    ((pullbackSquareNatIso y c b w hq).app (L.pullback x)).hom ≫
      (pullbackFunctor w).map ((pullbackSquareNatIso x b a z hp).app L).hom ≫
      ((L.pullback a).pullbackComp z w).hom ≫ eqToHom (congrArg (L.pullback a).pullback hv')
  rw [pullbackSquareNatIso_app, pullbackSquareNatIso_app, pullbackSquareNatIso_app]
  exact hh
end BandLine.Line

private theorem transportedGrid
    {C₀ C₁ C₂ C₃ C₄ C₅ : Type u} [Category C₀] [Category C₁] [Category C₂]
    [Category C₃] [Category C₄] [Category C₅]
    (X : C₀ ⥤ C₁) (Y : C₁ ⥤ C₂) (V : C₀ ⥤ C₂)
    (A : C₀ ⥤ C₃) (Z : C₃ ⥤ C₄) (W : C₄ ⥤ C₅) (V' : C₃ ⥤ C₅)
    (B : C₁ ⥤ C₄) (C : C₂ ⥤ C₅)
    (k : X ⋙ Y ≅ V) (l : Z ⋙ W ≅ V')
    (s : X ⋙ B ≅ A ⋙ Z) (t : Y ⋙ C ≅ B ⋙ W) (q : V ⋙ C ≅ A ⋙ V')
    (h : Functor.isoWhiskerRight k C ≪≫ q =
      Functor.isoWhiskerLeft X t ≪≫ Functor.isoWhiskerRight s W ≪≫ Functor.isoWhiskerLeft A l)
    (Hₓ : C₀ ⥤ C₁) (Hᵥ : C₀ ⥤ C₂) (Hᵤ : C₃ ⥤ C₄) (Hᵥ' : C₃ ⥤ C₅)
    (α : X ≅ Hₓ) (β : V ≅ Hᵥ) (γ : Z ≅ Hᵤ) (δ : V' ≅ Hᵥ')
    (J₀ : Hᵥ ≅ Hₓ ⋙ Y) (J₁ : Hᵥ' ≅ Hᵤ ⋙ W)
    (Q₀ : A ⋙ Hᵥ' ≅ Hᵥ ⋙ C) (S₀ : A ⋙ Hᵤ ≅ Hₓ ⋙ B)
    (hJ₀ : J₀ = β.symm ≪≫ k.symm ≪≫ Functor.isoWhiskerRight α Y)
    (hJ₁ : J₁ = δ.symm ≪≫ l.symm ≪≫ Functor.isoWhiskerRight γ W)
    (hQ₀ : Q₀ = Functor.isoWhiskerLeft A δ.symm ≪≫ q.symm ≪≫ Functor.isoWhiskerRight β C)
    (hS₀ : S₀ = Functor.isoWhiskerLeft A γ.symm ≪≫ s.symm ≪≫ Functor.isoWhiskerRight α B) :
    Q₀ ≪≫ Functor.isoWhiskerRight J₀ C ≪≫ Functor.isoWhiskerLeft Hₓ t =
      Functor.isoWhiskerLeft A J₁ ≪≫ Functor.isoWhiskerRight S₀ W := by
  rw [hJ₀, hJ₁, hQ₀, hS₀]
  have hi := congrArg Iso.inv h
  have hs := congrArg (fun n => n ≫ (Functor.isoWhiskerLeft X t).hom) hi
  simp only [Iso.trans_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id] at hs
  apply Iso.ext
  apply NatTrans.ext
  funext J
  have hc := congrArg (fun n => n.app J) hs
  simp only [NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app] at hc
  have hn := t.hom.naturality (α.hom.app J)
  change C.map (Y.map (α.hom.app J)) ≫ t.hom.app (Hₓ.obj J) =
    t.hom.app (X.obj J) ≫ W.map (B.map (α.hom.app J)) at hn
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc C (β.hom.app J) (β.inv.app J), Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Functor.map_comp_assoc W (γ.hom.app (A.obj J)) (γ.inv.app (A.obj J)), Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [hn]
  simpa only [Category.assoc] using congrArg
    (fun m => δ.inv.app (A.obj J) ≫ m ≫ W.map (B.map (α.hom.app J))) hc
private theorem comparisonSymm {C : Type u} [Category C] {A B X Y : C}
    (e : A ≅ X) (f : B ≅ Y) (h : X = Y) :
    (e ≪≫ eqToIso h ≪≫ f.symm).symm = f ≪≫ eqToIso h.symm ≪≫ e.symm := by
  cases h
  apply Iso.ext
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp, Category.comp_id]
namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y} {R : TopCat.Sheaf BandCat.{u} X}
    {S : TopCat.Sheaf BandCat.{u} Z} {Q : TopCat.Sheaf BandCat.{u} T}
    (a : ScalarMap O R) (b : ScalarMap R Q) (f : ScalarMap O S) (g : ScalarMap S Q)
    (h : a.comp b = f.comp g)
theorem pullbackSquareNatIso_symm :
    (pullbackSquareNatIso a b f g h).symm = pullbackSquareNatIso f g a b h.symm :=
  comparisonSymm (pullbackCompNatIso a b) (pullbackCompNatIso f g) (congrArg pullbackFunctor h)
end BandLine.Line
namespace BandLine.Line
variable {X Y Z T : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} {i : Z ⟶ Y} {j : T ⟶ X}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    (f : ScalarMap O R) (g : ScalarMap (BandScalarSheaf.onOpen hi O) (BandScalarSheaf.onOpen hj R))
    (h : (ScalarMap.openEmbedding hi O).comp g = f.comp (ScalarMap.openEmbedding hj R))
theorem openSquareBaseChangeNatIso_square :
    openSquareBaseChangeNatIso hi hj f g h =
      Functor.isoWhiskerLeft (pullbackFunctor f) (pullbackOpenNatIso (O := R) hj).symm ≪≫
      (pullbackSquareNatIso (ScalarMap.openEmbedding hi O) g f (ScalarMap.openEmbedding hj R) h).symm ≪≫
      Functor.isoWhiskerRight (pullbackOpenNatIso (O := O) hi) (pullbackFunctor g) := by
  rw [pullbackSquareNatIso_symm]
  dsimp only [openSquareBaseChangeNatIso, pullbackSquareNatIso]
  simp only [Iso.trans_assoc]
end BandLine.Line
private theorem eqIsoSymm {C : Type u} [Category C] {X Y : C} (h : X = Y) :
    (eqToIso h).symm = eqToIso h.symm := by cases h; rfl
namespace BandLine.Line
variable {X : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} X} {U V : Opens X} (h : V ≤ U)
theorem restrictionInclusionNatIso_canonical :
    restrictionInclusionNatIso (O := O) h =
      (pullbackOpenNatIso (O := O) V.isOpenEmbedding).symm ≪≫
      (pullbackCompNatIso (ScalarMap.openEmbedding U.isOpenEmbedding O) (ScalarMap.inclusion O h) ≪≫
        eqToIso (congrArg pullbackFunctor (ScalarMap.inclusion_square O h))).symm ≪≫
      Functor.isoWhiskerRight (pullbackOpenNatIso (O := O) U.isOpenEmbedding)
        (pullbackFunctor (ScalarMap.inclusion O h)) := by
  rw [restrictionInclusionNatIso_eq]
  dsimp only [restrictionInclusionCanonical]
  rw [Iso.trans_symm, eqIsoSymm]
  simp only [Iso.trans_assoc]
end BandLine.Line
namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R) {U V : Opens Y} (h : V ≤ U)
-- Preserve the generic endpoint constructor form in this native specialization.
private abbrev restrictionScalarGrid :=
  pullbackSquare_pastingNatIso (ScalarMap.openEmbedding U.isOpenEmbedding O) (ScalarMap.inclusion O h)
      (ScalarMap.openEmbedding V.isOpenEmbedding O) f (ScalarMap.openEmbedding (f.pre U).isOpenEmbedding R)
      (ScalarMap.inclusion R (f.pre_mono h)) (ScalarMap.openEmbedding (f.pre V).isOpenEmbedding R)
      (f.onOpen U) (f.onOpen V) (f.onOpen_square U) (f.onOpen_inclusion h)
      (ScalarMap.inclusion_square O h) (ScalarMap.inclusion_square R (f.pre_mono h)) (f.onOpen_square V)
theorem restrictionInclusion_baseChange :
    pullbackOpenBaseChangeNatIso f V ≪≫
      Functor.isoWhiskerRight (restrictionInclusionNatIso (O := O) h) (pullbackFunctor (f.onOpen V)) ≪≫
      Functor.isoWhiskerLeft (onOpenFunctor U.isOpenEmbedding)
        (pullbackSquareNatIso (ScalarMap.inclusion O h) (f.onOpen V) (f.onOpen U)
          (ScalarMap.inclusion R (f.pre_mono h)) (f.onOpen_inclusion h)) =
    Functor.isoWhiskerLeft (pullbackFunctor f) (restrictionInclusionNatIso (O := R) (f.pre_mono h)) ≪≫
      Functor.isoWhiskerRight (pullbackOpenBaseChangeNatIso f U)
        (pullbackFunctor (ScalarMap.inclusion R (f.pre_mono h))) := by
  have hg := restrictionScalarGrid f h
  exact transportedGrid
    (pullbackFunctor (ScalarMap.openEmbedding U.isOpenEmbedding O))
    (pullbackFunctor (ScalarMap.inclusion O h)) (pullbackFunctor (ScalarMap.openEmbedding V.isOpenEmbedding O))
    (pullbackFunctor f) (pullbackFunctor (ScalarMap.openEmbedding (f.pre U).isOpenEmbedding R))
    (pullbackFunctor (ScalarMap.inclusion R (f.pre_mono h)))
    (pullbackFunctor (ScalarMap.openEmbedding (f.pre V).isOpenEmbedding R))
    (pullbackFunctor (f.onOpen U)) (pullbackFunctor (f.onOpen V))
    (pullbackCompNatIso (ScalarMap.openEmbedding U.isOpenEmbedding O) (ScalarMap.inclusion O h) ≪≫
      eqToIso (congrArg pullbackFunctor (ScalarMap.inclusion_square O h)))
    (pullbackCompNatIso (ScalarMap.openEmbedding (f.pre U).isOpenEmbedding R) (ScalarMap.inclusion R (f.pre_mono h)) ≪≫
      eqToIso (congrArg pullbackFunctor (ScalarMap.inclusion_square R (f.pre_mono h))))
    (pullbackSquareNatIso (ScalarMap.openEmbedding U.isOpenEmbedding O) (f.onOpen U) f
      (ScalarMap.openEmbedding (f.pre U).isOpenEmbedding R) (f.onOpen_square U))
    (pullbackSquareNatIso (ScalarMap.inclusion O h) (f.onOpen V) (f.onOpen U)
      (ScalarMap.inclusion R (f.pre_mono h)) (f.onOpen_inclusion h))
    (pullbackSquareNatIso (ScalarMap.openEmbedding V.isOpenEmbedding O) (f.onOpen V) f
      (ScalarMap.openEmbedding (f.pre V).isOpenEmbedding R) (f.onOpen_square V))
    hg
    (onOpenFunctor (O := O) U.isOpenEmbedding) (onOpenFunctor (O := O) V.isOpenEmbedding)
    (onOpenFunctor (O := R) (f.pre U).isOpenEmbedding) (onOpenFunctor (O := R) (f.pre V).isOpenEmbedding)
    (pullbackOpenNatIso (O := O) U.isOpenEmbedding) (pullbackOpenNatIso (O := O) V.isOpenEmbedding)
    (pullbackOpenNatIso (O := R) (f.pre U).isOpenEmbedding) (pullbackOpenNatIso (O := R) (f.pre V).isOpenEmbedding)
    (restrictionInclusionNatIso (O := O) h) (restrictionInclusionNatIso (O := R) (f.pre_mono h))
    (pullbackOpenBaseChangeNatIso f V) (pullbackOpenBaseChangeNatIso f U)
    (restrictionInclusionNatIso_canonical (O := O) h)
    (restrictionInclusionNatIso_canonical (O := R) (f.pre_mono h))
    (openSquareBaseChangeNatIso_square V.isOpenEmbedding (f.pre V).isOpenEmbedding f (f.onOpen V) (f.onOpen_square V))
    (openSquareBaseChangeNatIso_square U.isOpenEmbedding (f.pre U).isOpenEmbedding f (f.onOpen U) (f.onOpen_square U))
end BandLine.Line

private theorem gridIsoAt
    {C₀ C₁ C₂ C₃ C₄ C₅ : Type u} [Category C₀] [Category C₁] [Category C₂]
    [Category C₃] [Category C₄] [Category C₅]
    (A : C₀ ⥤ C₃) (H₀ : C₀ ⥤ C₁) (H₁ : C₀ ⥤ C₂) (H₂ : C₃ ⥤ C₄) (H₃ : C₃ ⥤ C₅)
    (Y : C₁ ⥤ C₂) (B : C₁ ⥤ C₄) (C : C₂ ⥤ C₅) (W : C₄ ⥤ C₅)
    (t : Y ⋙ C ≅ B ⋙ W) (J₀ : H₁ ≅ H₀ ⋙ Y) (J₁ : H₃ ≅ H₂ ⋙ W)
    (Q₀ : A ⋙ H₃ ≅ H₁ ⋙ C) (S₀ : A ⋙ H₂ ≅ H₀ ⋙ B)
    (h : Q₀ ≪≫ Functor.isoWhiskerRight J₀ C ≪≫ Functor.isoWhiskerLeft H₀ t =
      Functor.isoWhiskerLeft A J₁ ≪≫ Functor.isoWhiskerRight S₀ W) (L : C₀) :
    Q₀.app L ≪≫ C.mapIso (J₀.app L) ≪≫ t.app (H₀.obj L) =
      J₁.app (A.obj L) ≪≫ W.mapIso (S₀.app L) := by
  have hh := congrArg (fun e => e.app L) h
  exact hh
namespace BandLine.Line
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R) {U V : Opens Y} (h : V ≤ U) (L : Line O)
private abbrev restrictionGridAt :=
  gridIsoAt
    (pullbackFunctor f) (onOpenFunctor U.isOpenEmbedding)
    (onOpenFunctor (O := O) V.isOpenEmbedding)
    (onOpenFunctor (O := R) (f.pre U).isOpenEmbedding) (onOpenFunctor (O := R) (f.pre V).isOpenEmbedding)
    (pullbackFunctor (ScalarMap.inclusion O h)) (pullbackFunctor (f.onOpen U)) (pullbackFunctor (f.onOpen V))
    (pullbackFunctor (ScalarMap.inclusion R (f.pre_mono h)))
    (pullbackSquareNatIso (ScalarMap.inclusion O h) (f.onOpen V) (f.onOpen U)
      (ScalarMap.inclusion R (f.pre_mono h)) (f.onOpen_inclusion h))
    (restrictionInclusionNatIso (O := O) h) (restrictionInclusionNatIso (O := R) (f.pre_mono h))
    (pullbackOpenBaseChangeNatIso f V) (pullbackOpenBaseChangeNatIso f U) (restrictionInclusion_baseChange f h) L
private theorem baseChangeIsoAt (M : Line O) (W : Opens Y) :
    (pullbackOpenBaseChangeNatIso f W).app M = M.pullbackOpenBaseChange f W := by
  apply Iso.ext
  rfl
private theorem pullbackObjAt : (pullbackFunctor f).obj L = L.pullback f := rfl
private theorem openObjAt : (onOpenFunctor U.isOpenEmbedding).obj L = L.onOpen U.isOpenEmbedding := rfl
private theorem restrictionGridIso_explicit :
    L.pullbackOpenBaseChange f V ≪≫
      (pullbackFunctor (f.onOpen V)).mapIso (restrictionInclusionIso h L) ≪≫
      (L.onOpen U.isOpenEmbedding).pullbackSquare (ScalarMap.inclusion O h) (f.onOpen V) (f.onOpen U)
        (ScalarMap.inclusion R (f.pre_mono h)) (f.onOpen_inclusion h) =
    restrictionInclusionIso (f.pre_mono h) (L.pullback f) ≪≫
      (pullbackFunctor (ScalarMap.inclusion R (f.pre_mono h))).mapIso (L.pullbackOpenBaseChange f U) := by
  have hh := restrictionGridAt f h L
  simpa only [pullbackSquareNatIso_app, baseChangeIsoAt, restrictionInclusionIso, pullbackObjAt, openObjAt] using hh
theorem restrictionInclusion_baseChange_app :
    (L.pullbackOpenBaseChange f V).hom ≫
      (pullbackFunctor (f.onOpen V)).map (restrictionInclusionIso h L).hom ≫
      ((L.onOpen U.isOpenEmbedding).pullbackSquare (ScalarMap.inclusion O h) (f.onOpen V) (f.onOpen U)
        (ScalarMap.inclusion R (f.pre_mono h)) (f.onOpen_inclusion h)).hom =
    (restrictionInclusionIso (f.pre_mono h) (L.pullback f)).hom ≫
      (pullbackFunctor (ScalarMap.inclusion R (f.pre_mono h))).map (L.pullbackOpenBaseChange f U).hom := by
  have hh := congrArg Iso.hom (restrictionGridIso_explicit f h L)
  simpa only [Iso.trans_hom, Functor.mapIso_hom] using hh

theorem restrictionInclusion_baseChange_transport (A : Line (BandScalarSheaf.onOpen U.isOpenEmbedding O))
    (ρ : L.onOpen U.isOpenEmbedding ≅ A) :
    (L.pullbackOpenBaseChange f V).hom ≫
      (pullbackFunctor (f.onOpen V)).map
        ((restrictionInclusionIso h L).hom ≫ (pullbackFunctor (ScalarMap.inclusion O h)).map ρ.hom) ≫
      (A.pullbackSquare (ScalarMap.inclusion O h) (f.onOpen V) (f.onOpen U)
        (ScalarMap.inclusion R (f.pre_mono h)) (f.onOpen_inclusion h)).hom =
    (restrictionInclusionIso (f.pre_mono h) (L.pullback f)).hom ≫
      (pullbackFunctor (ScalarMap.inclusion R (f.pre_mono h))).map
        ((L.pullbackOpenBaseChange f U).hom ≫ (pullbackFunctor (f.onOpen U)).map ρ.hom) := by
  simp only [Functor.map_comp, Category.assoc]
  rw [pullbackSquare_naturality]
  have hh := congrArg (fun k => k ≫
    (pullbackFunctor (ScalarMap.inclusion R (f.pre_mono h))).map
      ((pullbackFunctor (f.onOpen U)).map ρ.hom)) (restrictionInclusion_baseChange_app f h L)
  simpa only [Category.assoc] using hh
end BandLine.Line
namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
    (d : LineData O U) (j : κ)
theorem refinementPullback_local :
    (refinementPullback f V r hV cover coverV d).hom.hom.localMap j =
      (refinementPullbackLocal f V r hV d j).hom := by
  apply (cancel_epi ((Line.pullbackFunctor (f.onOpen (V j))).mapIso (refinementLocalIso V r hV cover d j)).hom).mp
  apply (cancel_epi (((lineDescentFunctor cover).obj d).pullbackOpenBaseChange f (V j)).hom).mp
  simp only [Functor.mapIso_hom]
  rw [refinementPullback_local_recovery]
  have hh := Line.restrictionInclusion_baseChange_transport f (hV j) ((lineDescentFunctor cover).obj d)
    (d.obj.localLine d.property (r j)) (d.obj.lineRecovery cover d.property (r j))
  rw [refinementPullbackLocal_eq, refinementLocalIso_hom, pullbackLocalIso_hom]
  simpa only [Line.pullbackOpenBaseChange] using hh.symm
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
    (d e : LineData O U)
private theorem refinementPullbackTensorLeft_local (j : κ) :
    ((pullbackDataFunctor coverV f).map (refinementTensor V r hV cover coverV d e).hom ≫
      (pullbackTensorData coverV f (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom ≫
      tensorLineDataMap (pullback_cover coverV f)
        (refinementPullback f V r hV cover coverV d).hom (refinementPullback f V r hV cover coverV e).hom).hom.localMap j =
    ((d.obj.localLine d.property (r j)).pullbackTwiceTensor (e.obj.localLine e.property (r j)) (ScalarMap.inclusion O (hV j)) (f.onOpen (V j))).hom ≫
      (((d.obj.localLine d.property (r j)).pullback (ScalarMap.inclusion O (hV j))).pullback (f.onOpen (V j))).tensorMap (((e.obj.localLine e.property (r j)).pullback (ScalarMap.inclusion O (hV j))).pullback (f.onOpen (V j)))
        ((d.obj.localLine d.property (r j)).pullbackSquare (ScalarMap.inclusion O (hV j)) (f.onOpen (V j)) (f.onOpen (U (r j))) (ScalarMap.inclusion R (f.pre_mono (hV j))) (f.onOpen_inclusion (hV j))).hom
        ((e.obj.localLine e.property (r j)).pullbackSquare (ScalarMap.inclusion O (hV j)) (f.onOpen (V j)) (f.onOpen (U (r j))) (ScalarMap.inclusion R (f.pre_mono (hV j))) (f.onOpen_inclusion (hV j))).hom := by
  simp only [ObjectProperty.FullSubcategory.comp_hom, compose_local]
  dsimp only [pullbackDataFunctor, pullbackLineDataMap, refinementFunctor, tensorLineDataMap, ObjectProperty.homMk_hom]
  erw [pullbackDataMap_local, refinementTensor_local, pullbackTensorData_local, tensorDataMap_local]
  rw [refinementPullback_local f V r hV cover coverV d j,
    refinementPullback_local f V r hV cover coverV e j]
  rfl
private theorem refinementPullbackTensorRight_local (j : κ) :
    ((refinementPullback f V r hV cover coverV (tensorLineData cover d e)).hom ≫
      (refinementFunctor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f)).map (pullbackTensorData cover f d e).hom ≫
      (refinementTensor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom).hom.localMap j =
    (((d.obj.localLine d.property (r j)).tensor (e.obj.localLine e.property (r j))).pullbackSquare (ScalarMap.inclusion O (hV j)) (f.onOpen (V j)) (f.onOpen (U (r j))) (ScalarMap.inclusion R (f.pre_mono (hV j))) (f.onOpen_inclusion (hV j))).hom ≫
      ((d.obj.localLine d.property (r j)).pullbackTwiceTensor (e.obj.localLine e.property (r j)) (f.onOpen (U (r j))) (ScalarMap.inclusion R (f.pre_mono (hV j)))).hom := by
  simp only [ObjectProperty.FullSubcategory.comp_hom, compose_local]
  dsimp only [pullbackDataFunctor, pullbackLineDataMap, refinementFunctor, tensorLineDataMap, ObjectProperty.homMk_hom]
  erw [refinementPullback_local, refinementDataMap_local, pullbackTensorData_local, refinementTensor_local]
  rfl
theorem refinementPullback_tensor :
    (pullbackDataFunctor coverV f).map (refinementTensor V r hV cover coverV d e).hom ≫
      (pullbackTensorData coverV f (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom ≫
      tensorLineDataMap (pullback_cover coverV f)
        (refinementPullback f V r hV cover coverV d).hom (refinementPullback f V r hV cover coverV e).hom =
    (refinementPullback f V r hV cover coverV (tensorLineData cover d e)).hom ≫
      (refinementFunctor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f)).map (pullbackTensorData cover f d e).hom ≫
      (refinementTensor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom := by
  apply ObjectProperty.hom_ext
  apply Hom.ext
  intro j
  exact (refinementPullbackTensorLeft_local f V r hV cover coverV d e j).trans
    ((Line.pullbackSquare_tensor (d.obj.localLine d.property (r j)) (e.obj.localLine e.property (r j))
      (ScalarMap.inclusion O (hV j)) (f.onOpen (V j)) (f.onOpen (U (r j)))
      (ScalarMap.inclusion R (f.pre_mono (hV j))) (f.onOpen_inclusion (hV j))).symm.trans
        (refinementPullbackTensorRight_local f V r hV cover coverV d e j).symm)
end BandScalarSheaf.NativeOpenActionData

namespace BandScalarSheaf.NativeOpenActionData
variable {X Y : TopCat.{u}} {O : TopCat.Sheaf BandCat.{u} Y}
    {R : TopCat.Sheaf BandCat.{u} X} (f : ScalarMap O R)
    {ι κ : Type u} {U : ι → Opens Y} (V : κ → Opens Y) (r : κ → ι) (hV : ∀ a, V a ≤ U (r a))
    (cover : ∀ y : Y, ∃ i, y ∈ U i) (coverV : ∀ y : Y, ∃ a, y ∈ V a)
    (d e : LineData O U)
theorem refinementPullback_tensor_display :
    displayLineDataFunctor.map ((pullbackDataFunctor coverV f).map (refinementTensor V r hV cover coverV d e).hom) ≫
      displayLineDataFunctor.map ((pullbackTensorData coverV f (refinementLineData V r hV cover d) (refinementLineData V r hV cover e)).hom) ≫
      displayLineDataFunctor.map (tensorLineDataMap (pullback_cover coverV f)
        (refinementPullback f V r hV cover coverV d).hom (refinementPullback f V r hV cover coverV e).hom) =
    displayLineDataFunctor.map ((refinementPullback f V r hV cover coverV (tensorLineData cover d e)).hom) ≫
      displayLineDataFunctor.map ((refinementFunctor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f)).map (pullbackTensorData cover f d e).hom) ≫
      displayLineDataFunctor.map ((refinementTensor (fun j => f.pre (V j)) r (fun j => f.pre_mono (hV j))
        (pullback_cover cover f) (pullback_cover coverV f) (pullbackLineData cover f d) (pullbackLineData cover f e)).hom) := by
  have h := congrArg displayLineDataFunctor.map (refinementPullback_tensor f V r hV cover coverV d e)
  simpa only [Functor.map_comp] using h
end BandScalarSheaf.NativeOpenActionData
