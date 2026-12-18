import SquareKit.SheafActionRefinement
import Applications.Orbifolds.MixedQuotient

/-! Evaluate a lift to an atlas and pull back its arrow label.
The comparison with quotient evaluation is the identity on the regular torsor. -/
noncomputable section
namespace Orbifolds.AtlasProbe
open CategoryTheory Opposite SquareKit SmoothOpenSite SmoothGeometricKL SmoothPresentationSite
open SheafRelation SheafActionRefinement SmoothQuotientProbe
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
variable {H : Type} [Group H] {M U V X Y : Sh}

def prolongMap (p : U ⟶ M) : dualSheaf U ⟶ dualSheaf M :=
  ⟨Functor.whiskerLeft dualStages p.hom⟩

def read (m : X ⟶ dualSheaf U) : product D X ⟶ U := ⟨{
  app A := ↾fun x => U.obj.map (stageMap (nilpotentEvaluation x.1)) (m.hom.app A x.2)
  naturality A B f := by
    ext x
    have h := NatTrans.naturality_apply m.hom f x.2
    change m.hom.app B (X.obj.map f x.2) = _ at h
    change U.obj.map _ (m.hom.app B (X.obj.map f x.2)) = _
    rw [h]
    exact (restrict_comp U _ _ _).trans
      ((congrArg (fun k => U.obj.map (stageMap k) (m.hom.app A x.2))
        (nilpotentEvaluation_natural f.unop.unop x.1)).trans (restrict_comp U _ _ _).symm) }⟩

theorem read_map (p : U ⟶ M) (m : X ⟶ dualSheaf U) :
    read (m ≫ prolongMap p) = read m ≫ p := by
  ext A x
  exact (NatTrans.naturality_apply p.hom (stageMap (nilpotentEvaluation x.1))
    (m.hom.app A x.2)).symm

variable (a : SheafActionQuotient.Action (locallyConstantGroup H) M) (p : U ⟶ M)

theorem act (A : Siteᵒᵖ) (d : (D).obj.obj A) (g : (locallyConstantGroup H).obj.obj A)
    (z : (dualSheaf M).obj.obj A) :
    M.obj.map (stageMap (nilpotentEvaluation d)) ((prolong a).act A g z) =
      a.act A g (M.obj.map (stageMap (nilpotentEvaluation d)) z) := by
  refine (a.natural (stageMap (nilpotentEvaluation d)) _ _).trans ?_
  have h := restrict_comp (locallyConstantGroupSheaf H) (inl _) (nilpotentEvaluation d) g
  rw [nilpotentEvaluation_inl] at h
  exact congrArg (fun k => a.act _ k _) (h.trans
    (congrArg (fun k => k g) ((locallyConstantGroupSheaf H).obj.map_id _)))

abbrev Lifted (X : Sh) := Object (prolong a) (prolongMap p) X

def charts (X : Sh) : Lifted a p X ⥤ Object a p (product D X) where
  obj m := ⟨read m.map⟩
  map {m n} h := by
    refine ⟨snd _ _ ≫ h.label, ?_⟩
    change a.onMap _ (read n.map ≫ p) = read m.map ≫ p
    rw [← read_map, ← read_map]
    ext A x
    exact (act a A x.1 (h.label.hom.app A x.2)
      ((n.map ≫ prolongMap p).hom.app A x.2)).symm.trans
        (congrArg (fun k => M.obj.map (stageMap (nilpotentEvaluation x.1))
          (k.hom.app A x.2)) h.relation)
  map_id _ := SheafActionPresentation.Arrow.ext _ _ rfl
  map_comp _ _ := SheafActionPresentation.Arrow.ext _ _ rfl

def square (X : Sh) :
    quotient (prolong a) (prolongMap p) ⋙ comparison a X ≅
      charts a p X ⋙ quotient a p :=
  NatIso.ofComponents (fun m => SheafActionQuotient.Arrow.toIso {
    torsorArrow := SheafTorsor.Arrow.ident _
    preserves x g := by
      change a.act x.obj g ((read m.map ≫ p).hom.app x.obj x.val) = _
      rw [← read_map]
      exact (act a x.obj x.val.1 g _).symm })
    (fun {_ _} _ => by
      apply SheafActionQuotient.Arrow.ext
      apply SheafTorsor.Arrow.ext
      ext x g
      rfl)

/-- On this site every local lift can be refined to full dual parameters. -/
instance prolongSurjective [Presheaf.IsLocallySurjective SmoothOpenSite.topology p.hom] :
    Presheaf.IsLocallySurjective SmoothOpenSite.topology (prolongMap p).hom where
  imageSieve_mem {A} x := by
    let R := Presheaf.imageSieve p.hom (U := op (dual A.unop)) x
    apply SmoothOpenSite.topology.superset_covering _ (dualParameterSieve_cover R
      (Presheaf.imageSieve_mem SmoothOpenSite.topology p.hom x) A.unop (𝟙 _))
    intro B f h
    exact h

abbrev twice (X : Sh) := charts (prolong a) (prolongMap p) X ⋙ charts a p (product D X)

def doubleSquare (X : Sh) :
    quotient (prolong (prolong a)) (prolongMap (prolongMap p)) ⋙
      comparison (prolong a) X ⋙ comparison a (product D X) ≅
    twice a p X ⋙ quotient a p :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (square (prolong a) (prolongMap p) X) _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (square a p (product D X)) ≪≫
    (Functor.associator _ _ _).symm

theorem parameter (f : Y ⟶ X) :
    restriction (prolong (prolong a)) (prolongMap (prolongMap p)) f ⋙ twice a p Y =
      twice a p X ⋙ restriction a p
        (SheafFunction.parameterMap D (SheafFunction.parameterMap D f)) := rfl

theorem refinement (r : V ⟶ U) (m : Lifted a (r ≫ p) X) :
    ((charts a p X).obj ⟨m.map ≫ prolongMap r⟩).map =
      ((refine a p r).obj ((charts a (r ≫ p) X).obj m)).map :=
  read_map r m.map

theorem generates [Presheaf.IsLocallySurjective SmoothOpenSite.topology p.hom] :
    StackLocalGeneration.LocallyGenerating SheafCover.topology
      (quotientTransformation (prolong (prolong a)) (prolongMap (prolongMap p))) :=
  quotientLocallyGenerating _ _

theorem change_label (r : V ⟶ U) {m n : Lifted a (r ≫ p) X} (f : m ⟶ n) :
    ((charts a p X).map ((refine (prolong a) (prolongMap p) (prolongMap r)).map f)).label =
      ((refine a p r).map ((charts a (r ≫ p) X).map f)).label := rfl

theorem repeat_read (r : V ⟶ U) (m : X ⟶ dualSheaf (dualSheaf V)) :
    read (read (m ≫ prolongMap (prolongMap r))) = read (read m) ≫ r := by
  rw [read_map,read_map]

theorem composite {W : Sh} (r : V ⟶ U) (s : W ⟶ V) :
    refine (X := X) (prolong (prolong a)) (prolongMap (prolongMap (r ≫ p)))
      (prolongMap (prolongMap s)) ⋙
    refine (prolong (prolong a)) (prolongMap (prolongMap p)) (prolongMap (prolongMap r)) =
    refine (prolong (prolong a)) (prolongMap (prolongMap p))
      (prolongMap (prolongMap (s ≫ r))) := rfl

def constant (U : Sh) : U ⟶ dualSheaf U := ⟨{
  app A := U.obj.map (stageMap (inl A.unop.unop))
  naturality A B f := by
    ext x
    exact (restrict_comp U _ _ x).trans
      ((congrArg (fun k => U.obj.map (stageMap k) x) (dualMap_inl f.unop.unop).symm).trans
        (restrict_comp U _ _ x).symm) }⟩

theorem constant_zero (U : Sh) : constant U ≫ dualSheafZero U = 𝟙 U := by
  ext A x
  refine (restrict_comp U (inl _) (dualZero _) x).trans ?_
  rw [inl_dualZero]
  exact congrArg (fun k => k x) (U.obj.map_id A)

def includeCharts (X : Sh) : Object a p X ⥤ Lifted a p X where
  obj m := ⟨m.map ≫ constant U⟩
  map {m n} h := by
    refine ⟨h.label, ?_⟩
    ext A x
    have e (k : X ⟶ U) :
        (k ≫ constant U ≫ prolongMap p).hom.app A x =
          M.obj.map (stageMap (inl _)) ((k ≫ p).hom.app A x) :=
      NatTrans.naturality_apply p.hom _ _
    change (prolong a).act A _ ((n.map ≫ constant U ≫ prolongMap p).hom.app A x) =
      (m.map ≫ constant U ≫ prolongMap p).hom.app A x
    rw [e,e]
    exact (a.natural (stageMap (inl _)) _ _).symm.trans
      (congrArg (fun k => M.obj.map (stageMap (inl _)) (k.hom.app A x)) h.relation)
  map_id _ := SheafActionPresentation.Arrow.ext _ _ rfl
  map_comp _ _ := SheafActionPresentation.Arrow.ext _ _ rfl

instance (X : Sh) : (includeCharts a p X).Faithful where
  map_injective h := SheafActionPresentation.Arrow.ext _ _ (congrArg (fun k => k.label) h)

end Orbifolds.AtlasProbe
