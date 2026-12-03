import SquareKit.SmoothNativeGroupoid
import SquareKit.SheafGroupoid

/-! Realization of native operations through the actual composable-arrow pullback. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid.Realization
open CategoryTheory CategoryTheory.Limits ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {n : ℕ} {O A : Type}
  [TopologicalSpace O] [ChartedSpace (Space n) O] [IsManifold (modelWithCorners n) ∞ O]
  [TopologicalSpace A] [ChartedSpace (Space n) A] [IsManifold (modelWithCorners n) ∞ A]
  (G : Operations O A) [G.Laws] (S : G.Geometry (n := n))

abbrev source := map G.source S.source_etale.contMDiff
abbrev target := map G.target S.target_etale.contMDiff
abbrev first := map (n := n) (m := n) (fun q : S.Composable => q.val.1) (sheets S.target_etale.contMDiff S.source_etale).smooth_proj
abbrev second := map (fun q : S.Composable => q.val.2) (model_second_smooth S.target_etale.contMDiff S.source_etale)
abbrev square := model_isPullback S.target_etale.contMDiff S.source_etale
abbrev comparison : object n S.Composable ≅ pullback (target G S) (source G S) := (square G S).isoPullback

def composition : pullback (target G S) (source G S) ⟶ object n A :=
  (comparison G S).inv ≫ map (fun q : S.Composable => G.composition q) S.composition_smooth

theorem composition_source : composition G S ≫ source G S = pullback.fst _ _ ≫ source G S := by
  change ((comparison G S).inv ≫ map _ _) ≫ map _ _ = _
  rw [Category.assoc, ← map_comp]
  have he : G.source ∘ (fun q : S.Composable => G.composition q) =
      G.source ∘ (fun q : S.Composable => q.val.1) :=
    funext fun q => Operations.Laws.comp_source (G := G) q.val.1 q.val.2 q.property
  have hm : map (G.source ∘ (fun q : S.Composable => G.composition q))
      (S.source_etale.contMDiff.comp S.composition_smooth) = first G S ≫ source G S := by
    rw [first, source, ← map_comp (fun q : S.Composable => q.val.1) G.source
      (sheets S.target_etale.contMDiff S.source_etale).smooth_proj S.source_etale.contMDiff]
    congr 1
  rw [hm, ← Category.assoc]
  have h := (square G S).isoPullback_hom_fst
  change (comparison G S).hom ≫ pullback.fst _ _ = first G S at h
  change ((comparison G S).inv ≫ first G S) ≫ source G S = _
  rw [← h]
  simp

theorem composition_target : composition G S ≫ target G S = pullback.snd _ _ ≫ target G S := by
  change ((comparison G S).inv ≫ map _ _) ≫ map _ _ = _
  rw [Category.assoc, ← map_comp]
  have he : G.target ∘ (fun q : S.Composable => G.composition q) =
      G.target ∘ (fun q : S.Composable => q.val.2) :=
    funext fun q => Operations.Laws.comp_target (G := G) q.val.1 q.val.2 q.property
  have hm : map (G.target ∘ (fun q : S.Composable => G.composition q))
      (S.target_etale.contMDiff.comp S.composition_smooth) = second G S ≫ target G S := by
    rw [second, target, ← map_comp (fun q : S.Composable => q.val.2) G.target
      (model_second_smooth S.target_etale.contMDiff S.source_etale) S.target_etale.contMDiff]
    congr 1
  rw [hm, ← Category.assoc]
  have h := (square G S).isoPullback_hom_snd
  change (comparison G S).hom ≫ pullback.snd _ _ = second G S at h
  change ((comparison G S).inv ≫ second G S) ≫ target G S = _
  rw [← h]
  simp

/-- Native structure maps become actual sheaf operations; laws are proved separately. -/
def operations : SheafGroupoid.Operations SmoothOpenSite.topology where
  objects := object n O
  arrows := object n A
  source := source G S
  target := target G S
  unit := map G.unit S.unit_smooth
  inverse := map G.inverse S.inverse_smooth
  comp := composition G S
  unit_source := by
    rw [source, ← map_comp, ← map_id]
    congr 1
    exact funext (Operations.Laws.unit_source (G := G))
  unit_target := by
    rw [target, ← map_comp, ← map_id]
    congr 1
    exact funext (Operations.Laws.unit_target (G := G))
  inverse_source := by
    rw [source, ← map_comp]
    change map _ _ = map _ _
    congr 1
    exact funext (Operations.Laws.inverse_source (G := G))
  inverse_target := by
    rw [target, ← map_comp]
    change map _ _ = map _ _
    congr 1
    exact funext (Operations.Laws.inverse_target (G := G))
  comp_source := composition_source G S
  comp_target := composition_target G S

section Lift
variable {k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Space k) X]
  [IsManifold (modelWithCorners k) ∞ X]
  (u v : X → A) (hu : ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ u)
  (hv : ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ v)
  (h : ∀ x, G.target (u x) = G.source (v x))

abbrev lift := modelLift S.target_etale.contMDiff S.source_etale u v h
abbrev lift_smooth := modelLift_smooth S.target_etale.contMDiff S.source_etale u v h hu hv.continuous

theorem lift_comparison :
    map (lift G S u v h) (lift_smooth G S u v hu hv h) ≫ (comparison G S).hom =
      pullback.lift (map u hu) (map v hv) (by
        rw [← map_comp, ← map_comp]
        congr 1
        exact funext h) := by
  apply pullback.hom_ext
  · rw [Category.assoc, (square G S).isoPullback_hom_fst]
    simp only [pullback.lift_fst]
    rw [← map_comp]
    rfl
  · rw [Category.assoc, (square G S).isoPullback_hom_snd]
    simp only [pullback.lift_snd]
    rw [← map_comp]
    rfl

theorem lift_composition :
    pullback.lift (map u hu) (map v hv) (by
      rw [← map_comp, ← map_comp]
      congr 1
      exact funext h) ≫ composition G S =
    map (fun x => G.comp (u x) (v x) (h x))
      (S.composition_smooth.comp (lift_smooth G S u v hu hv h)) := by
  rw [← lift_comparison G S u v hu hv h]
  simp only [composition, Category.assoc, Iso.hom_inv_id_assoc]
  exact (map_comp _ _ _ _).symm

theorem lift_composition_eq (w : X → A)
    (hw : ContMDiff (modelWithCorners k) (modelWithCorners n) ∞ w)
    (he : ∀ x, G.comp (u x) (v x) (h x) = w x) :
    pullback.lift (map u hu) (map v hv) (by
      rw [← map_comp, ← map_comp]
      congr 1
      exact funext h) ≫ composition G S = map w hw := by
  refine (lift_composition G S u v hu hv h).trans ?_
  congr 1
  exact funext he
end Lift

theorem rightUnit_law :
    pullback.lift (𝟙 _) (target G S ≫ (operations G S).unit) (by
      change 𝟙 _ ≫ (operations G S).target =
        ((operations G S).target ≫ (operations G S).unit) ≫ (operations G S).source
      simp only [Category.id_comp, Category.assoc, (operations G S).unit_source, Category.comp_id]) ≫
      composition G S = 𝟙 _ := by
  have h := lift_composition_eq G S id (G.unit ∘ G.target) contMDiff_id
    (S.unit_smooth.comp S.target_etale.contMDiff)
    (fun a => (Operations.Laws.unit_source (G := G) (G.target a)).symm)
    id contMDiff_id (Operations.Laws.comp_id (G := G))
  simpa only [operations, source, target,
    map_comp G.target G.unit S.target_etale.contMDiff S.unit_smooth, map_id] using h

theorem leftUnit_law :
    pullback.lift (source G S ≫ (operations G S).unit) (𝟙 _) (by
      simp [operations, ← map_comp]
      congr 1
      exact funext fun a => Operations.Laws.unit_target (G := G) (G.source a)) ≫
      composition G S = 𝟙 _ := by
  have h := lift_composition G S (G.unit ∘ G.source) id
    (S.unit_smooth.comp S.source_etale.contMDiff) contMDiff_id
    (fun a => Operations.Laws.unit_target (G := G) (G.source a))
  have he : (fun a => G.comp (G.unit (G.source a)) a
      (Operations.Laws.unit_target (G := G) (G.source a))) = id :=
    funext (Operations.Laws.id_comp (G := G))
  have hm : map (fun a => G.comp (G.unit (G.source a)) a
      (Operations.Laws.unit_target (G := G) (G.source a)))
      (S.composition_smooth.comp (lift_smooth G S (G.unit ∘ G.source) id
        (S.unit_smooth.comp S.source_etale.contMDiff) contMDiff_id
        (fun a => Operations.Laws.unit_target (G := G) (G.source a)))) = 𝟙 _ := by
    rw [← map_id]
    congr 1
  replace h := h.trans hm
  simpa only [operations, source, target, map_comp G.source G.unit S.source_etale.contMDiff S.unit_smooth, map_id] using h

theorem id_comp {X : Sheaf SmoothOpenSite.topology Type}
    {a b : (operations G S).Object X} (f : (operations G S).Arrow a b) :
    (SheafGroupoid.Operations.Arrow.ident (operations G S) a).comp (operations G S) f = f := by
  apply SheafGroupoid.Operations.Arrow.ext
  let l : object n A ⟶ pullback (target G S) (source G S) := pullback.lift (source G S ≫ (operations G S).unit) (𝟙 _) (by
    simp [operations, ← map_comp]
    congr 1
    exact funext fun a => Operations.Laws.unit_target (G := G) (G.source a))
  have hl : l ≫ composition G S = 𝟙 _ := leftUnit_law G S
  change pullback.lift (a.map ≫ (operations G S).unit) f.map _ ≫ composition G S = f.map
  have he : pullback.lift (a.map ≫ (operations G S).unit) f.map
      ((SheafGroupoid.Operations.Arrow.ident (operations G S) a).target.trans f.source.symm) =
      f.map ≫ l := by
    apply pullback.hom_ext
    · simp only [l, operations, Category.assoc, pullback.lift_fst]
      rw [← Category.assoc]
      exact congrArg (fun z => z ≫ (operations G S).unit) f.source.symm
    · simp [l, operations]
  exact (congrArg (fun z => z ≫ composition G S) he).trans (by rw [Category.assoc, hl]; exact Category.comp_id f.map)

theorem comp_id {X : Sheaf SmoothOpenSite.topology Type}
    {a b : (operations G S).Object X} (f : (operations G S).Arrow a b) :
    f.comp (operations G S) (SheafGroupoid.Operations.Arrow.ident (operations G S) b) = f := by
  apply SheafGroupoid.Operations.Arrow.ext
  let l : object n A ⟶ pullback (target G S) (source G S) :=
    pullback.lift (𝟙 _) (target G S ≫ (operations G S).unit) (by
      change 𝟙 _ ≫ (operations G S).target =
        ((operations G S).target ≫ (operations G S).unit) ≫ (operations G S).source
      simp only [Category.id_comp, Category.assoc, (operations G S).unit_source, Category.comp_id])
  have hl : l ≫ composition G S = 𝟙 _ := rightUnit_law G S
  change pullback.lift f.map (b.map ≫ (operations G S).unit) _ ≫ composition G S = f.map
  have he : pullback.lift f.map (b.map ≫ (operations G S).unit)
      (f.target.trans (SheafGroupoid.Operations.Arrow.ident (operations G S) b).source.symm) =
      f.map ≫ l := by
    apply pullback.hom_ext
    · simp [l, operations]
    · simp only [l, operations, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc]
      exact congrArg (fun z => z ≫ (operations G S).unit) f.target.symm
  exact (congrArg (fun z => z ≫ composition G S) he).trans
    (by rw [Category.assoc, hl]; exact Category.comp_id f.map)

theorem inverseLeft_law :
    pullback.lift (operations G S).inverse (𝟙 _) (by
      simpa only [operations, Category.id_comp] using (operations G S).inverse_target) ≫
      composition G S = target G S ≫ (operations G S).unit := by
  have h := lift_composition_eq G S G.inverse id S.inverse_smooth contMDiff_id
    (Operations.Laws.inverse_target (G := G)) (G.unit ∘ G.target)
    (S.unit_smooth.comp S.target_etale.contMDiff) (Operations.Laws.inv_comp (G := G))
  simpa only [operations, source, target,
    map_comp G.target G.unit S.target_etale.contMDiff S.unit_smooth, map_id] using h

theorem inverseRight_law :
    pullback.lift (𝟙 _) (operations G S).inverse (by
      simpa only [operations, Category.id_comp] using (operations G S).inverse_source.symm) ≫
      composition G S = source G S ≫ (operations G S).unit := by
  have h := lift_composition_eq G S id G.inverse contMDiff_id S.inverse_smooth
    (fun a => (Operations.Laws.inverse_source (G := G) a).symm) (G.unit ∘ G.source)
    (S.unit_smooth.comp S.source_etale.contMDiff) (Operations.Laws.comp_inv (G := G))
  simpa only [operations, source, target,
    map_comp G.source G.unit S.source_etale.contMDiff S.unit_smooth, map_id] using h

theorem inv_comp {X : Sheaf SmoothOpenSite.topology Type}
    {a b : (operations G S).Object X} (f : (operations G S).Arrow a b) :
    (f.inverse (operations G S)).comp (operations G S) f =
      SheafGroupoid.Operations.Arrow.ident (operations G S) b := by
  apply SheafGroupoid.Operations.Arrow.ext
  let l : object n A ⟶ pullback (target G S) (source G S) :=
    pullback.lift (operations G S).inverse (𝟙 _) (by
      simpa only [operations, Category.id_comp] using (operations G S).inverse_target)
  have hl : l ≫ composition G S = target G S ≫ (operations G S).unit := inverseLeft_law G S
  change pullback.lift (f.map ≫ (operations G S).inverse) f.map _ ≫ composition G S =
    b.map ≫ (operations G S).unit
  have he : pullback.lift (f.map ≫ (operations G S).inverse) f.map
      ((f.inverse (operations G S)).target.trans f.source.symm) = f.map ≫ l := by
    apply pullback.hom_ext <;> simp [l, operations]
  refine (congrArg (fun z => z ≫ composition G S) he).trans ?_
  rw [Category.assoc, hl, ← Category.assoc]
  exact congrArg (fun z => z ≫ (operations G S).unit) f.target

theorem comp_inv {X : Sheaf SmoothOpenSite.topology Type}
    {a b : (operations G S).Object X} (f : (operations G S).Arrow a b) :
    f.comp (operations G S) (f.inverse (operations G S)) =
      SheafGroupoid.Operations.Arrow.ident (operations G S) a := by
  apply SheafGroupoid.Operations.Arrow.ext
  let l : object n A ⟶ pullback (target G S) (source G S) :=
    pullback.lift (𝟙 _) (operations G S).inverse (by
      simpa only [operations, Category.id_comp] using (operations G S).inverse_source.symm)
  have hl : l ≫ composition G S = source G S ≫ (operations G S).unit := inverseRight_law G S
  change pullback.lift f.map (f.map ≫ (operations G S).inverse) _ ≫ composition G S =
    a.map ≫ (operations G S).unit
  have he : pullback.lift f.map (f.map ≫ (operations G S).inverse)
      (f.target.trans (f.inverse (operations G S)).source.symm) = f.map ≫ l := by
    apply pullback.hom_ext <;> simp [l, operations]
  refine (congrArg (fun z => z ≫ composition G S) he).trans ?_
  rw [Category.assoc, hl, ← Category.assoc]
  exact congrArg (fun z => z ≫ (operations G S).unit) f.source

abbrev tripleAnchor : S.Composable → O := fun q => G.target q.val.2
abbrev tripleAnchor_smooth := S.target_etale.contMDiff.comp
  (model_second_smooth S.target_etale.contMDiff S.source_etale)
abbrev Triple := Model (tripleAnchor_smooth G S) S.source_etale
abbrev tripleFirst : Triple G S → S.Composable := fun q => q.val.1
abbrev tripleLast : Triple G S → A := fun q => q.val.2
theorem tripleFirst_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (tripleFirst G S) := (sheets (tripleAnchor_smooth G S) S.source_etale).smooth_proj
abbrev tripleLast_smooth := model_second_smooth (tripleAnchor_smooth G S) S.source_etale
abbrev tripleSquare := model_isPullback (tripleAnchor_smooth G S) S.source_etale

abbrev tripleA : Triple G S → A := fun q => q.val.1.val.1
abbrev tripleB : Triple G S → A := fun q => q.val.1.val.2
abbrev tripleA_smooth := (sheets S.target_etale.contMDiff S.source_etale).smooth_proj.comp
  (tripleFirst_smooth G S)
abbrev tripleB_smooth := (model_second_smooth S.target_etale.contMDiff S.source_etale).comp
  (tripleFirst_smooth G S)

def tripleBC : Triple G S → S.Composable :=
  lift G S (tripleB G S) (tripleLast G S) (fun q => q.property)
theorem tripleBC_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (tripleBC G S) :=
  lift_smooth G S _ _ (tripleB_smooth G S) (tripleLast_smooth G S) _

def tripleLeft : Triple G S → S.Composable :=
  lift G S (fun q => G.composition q.val.1) (tripleLast G S)
    (fun q => (Operations.Laws.comp_target (G := G) _ _ _).trans q.property)
theorem tripleLeft_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (tripleLeft G S) :=
  lift_smooth G S _ _ (S.composition_smooth.comp (tripleFirst_smooth G S)) (tripleLast_smooth G S) _

def tripleRight : Triple G S → S.Composable :=
  lift G S (tripleA G S) (fun q => G.composition (tripleBC G S q))
    (fun q => q.val.1.property.trans (Operations.Laws.comp_source (G := G) _ _ _).symm)
theorem tripleRight_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (tripleRight G S) :=
  lift_smooth G S _ _ (tripleA_smooth G S) (S.composition_smooth.comp (tripleBC_smooth G S)) _

theorem triple_associativity :
    map (tripleLeft G S) (tripleLeft_smooth G S) ≫ map G.composition S.composition_smooth =
    map (tripleRight G S) (tripleRight_smooth G S) ≫ map G.composition S.composition_smooth := by
  rw [← map_comp, ← map_comp]
  congr 1
  funext q
  exact Operations.Laws.assoc (G := G) q.val.1.val.1 q.val.1.val.2 q.val.2
    q.val.1.property q.property

section PairMap
variable {X : Sheaf SmoothOpenSite.topology Type} (f g : X ⟶ object n A)
  (h : f ≫ target G S = g ≫ source G S)

def pairMap : X ⟶ object n S.Composable := (square G S).lift f g h
@[reassoc (attr := simp)] theorem pairMap_first : pairMap G S f g h ≫ first G S = f :=
  (square G S).lift_fst f g h
@[reassoc (attr := simp)] theorem pairMap_second : pairMap G S f g h ≫ second G S = g :=
  (square G S).lift_snd f g h

theorem pairMap_comparison : pairMap G S f g h ≫ (comparison G S).hom = pullback.lift f g h := by
  apply pullback.hom_ext
  · rw [Category.assoc, (square G S).isoPullback_hom_fst]
    exact (pairMap_first G S f g h).trans (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, (square G S).isoPullback_hom_snd]
    exact (pairMap_second G S f g h).trans (pullback.lift_snd _ _ _).symm

theorem pairMap_composition : pullback.lift f g h ≫ composition G S =
    pairMap G S f g h ≫ map G.composition S.composition_smooth := by
  rw [← pairMap_comparison G S f g h]
  simp only [composition, Category.assoc, Iso.hom_inv_id_assoc]
end PairMap

section TripleMap
variable {X : Sheaf SmoothOpenSite.topology Type} (f g h : X ⟶ object n A)
  (hfg : f ≫ target G S = g ≫ source G S)
  (hgh : g ≫ target G S = h ≫ source G S)

def tripleMap : X ⟶ object n (Triple G S) :=
  (tripleSquare G S).lift (pairMap G S f g hfg) h (by
    have he : map (tripleAnchor G S) (tripleAnchor_smooth G S) = second G S ≫ target G S :=
      map_comp _ _ _ _
    change pairMap G S f g hfg ≫ map (tripleAnchor G S) (tripleAnchor_smooth G S) = h ≫ source G S
    rw [he, ← Category.assoc, pairMap_second]
    exact hgh)

@[reassoc (attr := simp)] theorem tripleMap_first :
    tripleMap G S f g h hfg hgh ≫ map (tripleFirst G S) (tripleFirst_smooth G S) =
      pairMap G S f g hfg := (tripleSquare G S).lift_fst _ _ _
@[reassoc (attr := simp)] theorem tripleMap_last :
    tripleMap G S f g h hfg hgh ≫ map (tripleLast G S) (tripleLast_smooth G S) = h :=
  (tripleSquare G S).lift_snd _ _ _

@[reassoc (attr := simp)] theorem tripleMap_a :
    tripleMap G S f g h hfg hgh ≫ map (tripleA G S) (tripleA_smooth G S) = f := by
  have he : map (tripleA G S) (tripleA_smooth G S) =
      map (tripleFirst G S) (tripleFirst_smooth G S) ≫ first G S :=
      map_comp (tripleFirst G S) (fun q : S.Composable => q.val.1)
        (tripleFirst_smooth G S) (sheets S.target_etale.contMDiff S.source_etale).smooth_proj
  rw [he, ← Category.assoc, tripleMap_first, pairMap_first]

@[reassoc (attr := simp)] theorem tripleMap_b :
    tripleMap G S f g h hfg hgh ≫ map (tripleB G S) (tripleB_smooth G S) = g := by
  have he : map (tripleB G S) (tripleB_smooth G S) =
      map (tripleFirst G S) (tripleFirst_smooth G S) ≫ second G S :=
      map_comp (tripleFirst G S) (fun q : S.Composable => q.val.2)
        (tripleFirst_smooth G S) (model_second_smooth S.target_etale.contMDiff S.source_etale)
  rw [he, ← Category.assoc, tripleMap_first, pairMap_second]

theorem tripleMap_bc : tripleMap G S f g h hfg hgh ≫ map (tripleBC G S) (tripleBC_smooth G S) =
    pairMap G S g h hgh := by
  apply (square G S).hom_ext
  · change (_ ≫ _) ≫ first G S = _ ≫ first G S
    rw [pairMap_first, Category.assoc]
    have he : map (tripleBC G S) (tripleBC_smooth G S) ≫ first G S =
        map (tripleB G S) (tripleB_smooth G S) := (map_comp _ _ _ _).symm
    rw [he, tripleMap_b]
  · change (_ ≫ _) ≫ second G S = _ ≫ second G S
    rw [pairMap_second, Category.assoc]
    have he : map (tripleBC G S) (tripleBC_smooth G S) ≫ second G S =
        map (tripleLast G S) (tripleLast_smooth G S) := (map_comp _ _ _ _).symm
    rw [he, tripleMap_last]
theorem tripleMap_left
    (hl : (pairMap G S f g hfg ≫ map G.composition S.composition_smooth) ≫ target G S = h ≫ source G S) :
    tripleMap G S f g h hfg hgh ≫ map (tripleLeft G S) (tripleLeft_smooth G S) =
      pairMap G S (pairMap G S f g hfg ≫ map G.composition S.composition_smooth) h hl := by
  apply (square G S).hom_ext
  · change (_ ≫ _) ≫ first G S = _ ≫ first G S
    rw [pairMap_first, Category.assoc]
    have he : map (tripleLeft G S) (tripleLeft_smooth G S) ≫ first G S =
        map (tripleFirst G S) (tripleFirst_smooth G S) ≫ map G.composition S.composition_smooth := by
      rw [first, ← map_comp, ← map_comp]
      rfl
    rw [he, ← Category.assoc, tripleMap_first]
  · change (_ ≫ _) ≫ second G S = _ ≫ second G S
    rw [pairMap_second, Category.assoc]
    have he : map (tripleLeft G S) (tripleLeft_smooth G S) ≫ second G S =
        map (tripleLast G S) (tripleLast_smooth G S) := (map_comp _ _ _ _).symm
    rw [he, tripleMap_last]

theorem tripleMap_right
    (hr : f ≫ target G S = (pairMap G S g h hgh ≫ map G.composition S.composition_smooth) ≫ source G S) :
    tripleMap G S f g h hfg hgh ≫ map (tripleRight G S) (tripleRight_smooth G S) =
      pairMap G S f (pairMap G S g h hgh ≫ map G.composition S.composition_smooth) hr := by
  apply (square G S).hom_ext
  · change (_ ≫ _) ≫ first G S = _ ≫ first G S
    rw [pairMap_first, Category.assoc]
    have he : map (tripleRight G S) (tripleRight_smooth G S) ≫ first G S =
        map (tripleA G S) (tripleA_smooth G S) := (map_comp _ _ _ _).symm
    rw [he, tripleMap_a]
  · change (_ ≫ _) ≫ second G S = _ ≫ second G S
    rw [pairMap_second, Category.assoc]
    have he : map (tripleRight G S) (tripleRight_smooth G S) ≫ second G S =
        map (tripleBC G S) (tripleBC_smooth G S) ≫ map G.composition S.composition_smooth := by
      rw [second, ← map_comp, ← map_comp]
      rfl
    rw [he, ← Category.assoc, tripleMap_bc]

theorem pairMap_assoc
    (hl : (pairMap G S f g hfg ≫ map G.composition S.composition_smooth) ≫ target G S = h ≫ source G S)
    (hr : f ≫ target G S = (pairMap G S g h hgh ≫ map G.composition S.composition_smooth) ≫ source G S) :
    pairMap G S (pairMap G S f g hfg ≫ map G.composition S.composition_smooth) h hl ≫
        map G.composition S.composition_smooth =
      pairMap G S f (pairMap G S g h hgh ≫ map G.composition S.composition_smooth) hr ≫
        map G.composition S.composition_smooth := by
  rw [← tripleMap_left G S f g h hfg hgh hl, ← tripleMap_right G S f g h hfg hgh hr]
  simp only [Category.assoc]
  exact congrArg (fun z => tripleMap G S f g h hfg hgh ≫ z) (triple_associativity G S)
end TripleMap

theorem assoc {X : Sheaf SmoothOpenSite.topology Type}
    {a b c d : (operations G S).Object X}
    (f : (operations G S).Arrow a b) (g : (operations G S).Arrow b c)
    (h : (operations G S).Arrow c d) :
    (f.comp (operations G S) g).comp (operations G S) h =
      f.comp (operations G S) (g.comp (operations G S) h) := by
  apply SheafGroupoid.Operations.Arrow.ext
  simp only [SheafGroupoid.Operations.Arrow.comp, operations, pairMap_composition]
  exact pairMap_assoc G S f.map g.map h.map (f.target.trans g.source.symm)
    (g.target.trans h.source.symm) _ _

/-- Every native algebraic law holds over every sheaf parameter, through the
represented unit, inverse, and triple domains. -/
instance laws : (operations G S).Laws where
  id_comp := id_comp G S
  comp_id := comp_id G S
  inv_comp := inv_comp G S
  comp_inv := comp_inv G S
  assoc := assoc G S

end SquareKit.SmoothNativeGroupoid.Realization
