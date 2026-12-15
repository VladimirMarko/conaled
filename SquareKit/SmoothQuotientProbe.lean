import SquareKit.SmoothTorsorParameters
import SquareKit.SheafActionQuotient

/-! Maps from the infinitesimal line into a smooth action quotient. -/
noncomputable section
namespace SquareKit.SmoothQuotientProbe
open CategoryTheory Opposite SheafActionQuotient SheafRelation SmoothOpenSite
open SmoothGeometricKL SmoothPresentationSite
variable {H : Type} [Group H] {M X Y : Sheaf SmoothOpenSite.topology Type}
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology
variable (a : Action (locallyConstantGroup H) M)

/-- Pull a locally constant label to the dual stage before acting. -/
def prolong : Action (locallyConstantGroup H) (dualSheaf M) where
  act U g m := a.act (atStage (dual U.unop.unop))
    ((locallyConstantGroup H).obj.map (stageMap (inl U.unop.unop)) g) m
  one_act U m := by rw [map_one, a.one_act]
  mul_act U g h m := by rw [map_mul, a.mul_act]
  natural {U V} f g m := by
    refine (a.natural (stageMap (dualMap f.unop.unop)) _ _).trans ?_
    exact congrArg (fun k => a.act _ k _)
      ((restrict_comp (locallyConstantGroupSheaf H) _ _ g).trans
        ((congrArg (fun k => (locallyConstantGroupSheaf H).obj.map (stageMap k) g)
          (dualMap_inl f.unop.unop)).trans (restrict_comp (locallyConstantGroupSheaf H) _ _ g).symm))

/-- The projection pulls back the torsor. Its value at d is evaluation at d. -/
def evaluate (P : Object (prolong a) X) : Object a (product D X) where
  torsor := SheafTorsor.reindex P.torsor (snd D X)
  value x p := M.obj.map (stageMap (nilpotentEvaluation x.val.1))
    (P.value ((snd D X).hom.mapElements.obj x) p)
  natural {x y} f p := by
    have h := P.natural ((snd D X).hom.mapElements.map f) p
    let m := P.value ((snd D X).hom.mapElements.obj x) p
    refine (restrict_comp M _ f.hom.unop.unop m).trans ?_
    have hd : (D).obj.map f.hom x.val.1 = y.val.1 := congrArg Prod.fst f.map_val
    have he := nilpotentEvaluation_natural f.hom.unop.unop x.val.1
    rw [show (D).obj.map (stageMap f.hom.unop.unop) x.val.1 = y.val.1 from hd] at he
    rw [← he, ← restrict_comp]
    exact congrArg (fun v => M.obj.map (stageMap (nilpotentEvaluation y.val.1)) v) h
  equivariant x g p := by
    refine (congrArg (fun v => M.obj.map (stageMap (nilpotentEvaluation x.val.1)) v)
      (P.equivariant ((snd D X).hom.mapElements.obj x) g p)).trans ?_
    refine (a.natural (stageMap (nilpotentEvaluation x.val.1)) _ _).trans ?_
    have hg := restrict_comp (locallyConstantGroupSheaf H) (inl _) (nilpotentEvaluation x.val.1) g
    rw [nilpotentEvaluation_inl] at hg
    exact congrArg (fun k => a.act _ k _) (hg.trans
      (congrArg (fun k => k g) ((locallyConstantGroupSheaf H).obj.map_id _)))

def comparison (X : Sheaf SmoothOpenSite.topology Type) :
    Object (prolong a) X ⥤ Object a (product D X) where
  obj := evaluate a
  map f := {
    torsorArrow := f.torsorArrow.reindex (snd D X)
    preserves x p := congrArg (fun v => M.obj.map (stageMap (nilpotentEvaluation x.val.1)) v)
      (f.preserves ((snd D X).hom.mapElements.obj x) p) }


theorem comparison_baseChange (f : Y ⟶ X) :
    restriction f ⋙ comparison a Y =
      comparison a X ⋙ restriction (SheafFunction.parameterMap D f) := rfl

private theorem universal (A : Code) :
    dualMap (inl A) ≫ nilpotentEvaluation (eps A) = 𝟙 (dual A) := by
  apply dual_ext
  · rw [← Category.assoc, dualMap_inl, Category.assoc, nilpotentEvaluation_inl,
      Category.comp_id]
  · change smoothMap (nilpotentEvaluation (eps A)) (smoothMap (dualMap (inl A)) (eps A).val) =
      (eps A).val
    rw [dualMap, dualLift_eps]
    exact dualLift_eps _ _ _ _

private theorem read_value (P : Object (prolong a) X)
    (x : X.obj.Elements) (p : P.torsor.family.family.obj x) :
    (evaluate a P).value
      ((product D X).obj.elementsMk _ (eps x.obj.unop.unop,
        X.obj.map (stageMap (inl x.obj.unop.unop)) x.val))
      (P.torsor.family.family.map
        (ElementFamilies.along X.obj (stageMap (inl x.obj.unop.unop)) x.val) p) =
      P.value x p := by
  let A := x.obj.unop.unop
  have h := P.natural (ElementFamilies.along X.obj (stageMap (inl A)) x.val) p
  refine (congrArg (fun m => M.obj.map (stageMap (nilpotentEvaluation (eps A))) m)
    h.symm).trans ?_
  rw [show (dualSheaf M).obj.map (stageMap (inl A)) =
    M.obj.map (stageMap (dualMap (inl A))) from rfl, restrict_comp, universal]
  exact congrArg (fun k => k (P.value x p)) (M.obj.map_id _)

instance faithful (X : Sheaf SmoothOpenSite.topology Type) : (comparison a X).Faithful where
  map_injective {P Q} f g h := by
    apply SheafActionQuotient.Arrow.ext
    exact (parameterTorsorEquivalence (H := H) X).functor.map_injective
      (congrArg (fun k => k.torsorArrow) h)

instance full (X : Sheaf SmoothOpenSite.topology Type) : (comparison a X).Full where
  map_surjective {P Q} f := by
    obtain ⟨g,hg⟩ := (parameterTorsorEquivalence (H := H) X).functor.map_surjective
      (X := P.torsor) (Y := Q.torsor) f.torsorArrow
    refine ⟨⟨g,?_⟩,SheafActionQuotient.Arrow.ext _ _ hg⟩
    intro x p
    let A := x.obj.unop.unop
    let k := ElementFamilies.along X.obj (stageMap (inl A)) x.val
    let y := (product D X).obj.elementsMk (atStage (dual A))
      (eps A,X.obj.map (stageMap (inl A)) x.val)
    have h := f.preserves y (P.torsor.family.family.map k p)
    have e := congrArg (fun t => t.iso.hom.app y (P.torsor.family.family.map k p)) hg
    refine (read_value a Q x (g.iso.hom.app x p)).symm.trans ?_
    refine Eq.trans (congrArg ((evaluate a Q).value y) ?_) (h.trans (read_value a P x p))
    exact (NatTrans.naturality_apply g.iso.hom k p).symm.trans e

private def readMap (h : product D Y ⟶ M) : Y ⟶ dualSheaf M := ⟨{
  app U := ↾fun y => h.hom.app _ (eps U.unop.unop, Y.obj.map (stageMap (inl U.unop.unop)) y)
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro y
    let z : (product D Y).obj.obj (atStage (dual U.unop.unop)) :=
      (eps U.unop.unop,Y.obj.map (stageMap (inl U.unop.unop)) y)
    refine Eq.trans ?_ (NatTrans.naturality_apply h.hom (stageMap (dualMap f.unop.unop))
      z)
    apply congrArg (h.hom.app _)
    apply Prod.ext
    · exact (dualMap_eps _).symm
    · exact ((restrict_comp Y _ _ y).trans ((congrArg (fun k => Y.obj.map (stageMap k) y)
        (dualMap_inl f.unop.unop).symm).trans (restrict_comp Y _ _ y).symm)) }⟩

private theorem eval_read (h : product D Y ⟶ M) {A : Code}
    (d : (D).obj.obj (atStage A)) (y : Y.obj.obj (atStage A)) :
    M.obj.map (stageMap (nilpotentEvaluation d)) ((readMap h).hom.app _ y) =
      h.hom.app _ (d,y) := by
  let z : (product D Y).obj.obj (atStage (dual A)) := (eps A,Y.obj.map (stageMap (inl A)) y)
  refine (NatTrans.naturality_apply h.hom (stageMap (nilpotentEvaluation d))
    z).symm.trans ?_
  apply congrArg (h.hom.app _)
  apply Prod.ext
  · exact Subtype.ext (dualLift_eps _ _ _ _)
  · refine (restrict_comp Y (inl A) (nilpotentEvaluation d) y).trans ?_
    rw [nilpotentEvaluation_inl]
    exact congrArg (fun k => k y) (Y.obj.map_id _)

variable {a} {P : SheafTorsor.Torsor (locallyConstantGroup H) X}
  {Q : Object a (product D X)}

/-- An identification of the underlying torsor suffices to recover the
equivariant map, even if the torsor has no global section. -/
private def onTotal (i : SheafTorsor.Arrow (SheafTorsor.reindex P (snd D X)) Q.torsor) :
    product D (SplitSheaf.extension P.family) ⟶ M :=
  let pair : product D (SplitSheaf.extension P.family) ⟶
      SplitSheaf.extension (SheafTorsor.reindex P (snd D X)).family := ⟨{
    app _ := ↾fun z => ⟨(z.1,z.2.1),z.2.2⟩
    naturality _ _ _ := rfl }⟩
  pair ≫ (Q.transfer i).totalMap

set_option backward.isDefEq.respectTransparency false in
private def recover (i : SheafTorsor.Arrow (SheafTorsor.reindex P (snd D X)) Q.torsor) :
    Object (prolong a) X where
  torsor := P
  value x p := (readMap (onTotal (Q := Q) i)).hom.app x.obj ⟨x.val,p⟩
  natural {x y} f p := by
    have hn := NatTrans.naturality_apply (readMap (onTotal (Q := Q) i)).hom f.hom ⟨x.val,p⟩
    apply hn.symm.trans
    apply congrArg ((readMap (onTotal (Q := Q) i)).hom.app y.obj)
    apply ElementFamilies.total_ext X.obj f.map_val
    change P.family.family.map _ (P.family.family.map _ p) = _
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    congr 2
  equivariant x g p := by
    let A := x.obj.unop.unop
    let k := ElementFamilies.along X.obj (stageMap (inl A)) x.val
    let y := (product D X).obj.elementsMk (atStage (dual A))
      (eps A,X.obj.map (stageMap (inl A)) x.val)
    refine (congrArg (fun v => Q.value y (i.iso.hom.app y v)) (P.natural k g p)).trans ?_
    exact (congrArg (Q.value y) (i.equivariant y _ _)).trans (Q.equivariant y _ _)


private def recoveredIso (i : SheafTorsor.Arrow (SheafTorsor.reindex P (snd D X)) Q.torsor) :
    evaluate a (recover (Q := Q) i) ≅ Q :=
  SheafActionQuotient.Arrow.toIso {
    torsorArrow := i
    preserves x p := (eval_read (onTotal (Q := Q) i) x.val.1 ⟨x.val.2,p⟩).symm }

variable (a)

instance essentiallySurjective (X : Sheaf SmoothOpenSite.topology Type) :
    (comparison a X).EssSurj where
  mem_essImage Q := by
    let i := ((parameterTorsorEquivalence (H := H) X).counitIso.app Q.torsor).hom
    exact ⟨recover (P := SheafTorsor.reindex Q.torsor (parameterZero X)) (Q := Q) i,
      ⟨recoveredIso (P := SheafTorsor.reindex Q.torsor (parameterZero X)) (Q := Q) i⟩⟩

/-- The quotient of the dual-stage action classifies families on D × X.
The forward functor commutes strictly with parameter maps. -/
def equivalence (X : Sheaf SmoothOpenSite.topology Type) :
    Object (prolong a) X ≌ Object a (product D X) := by
  letI : (comparison a X).IsEquivalence := {}
  exact (comparison a X).asEquivalence

end SquareKit.SmoothQuotientProbe
