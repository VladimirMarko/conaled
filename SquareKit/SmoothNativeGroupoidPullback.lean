import SquareKit.SmoothNativeFunctor

/-! The native pullback groupoid along an étale map uses actual iterated pullback manifolds. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.SmoothNativeGroupoid.Pullback
open ManifoldRealization SmoothEtalePullback
open scoped Manifold ContDiff
variable {m n : ℕ} {B C X : Type}
  [TopologicalSpace B] [ChartedSpace (Space m) B] [IsManifold (modelWithCorners m) ∞ B]
  [TopologicalSpace C] [ChartedSpace (Space m) C] [IsManifold (modelWithCorners m) ∞ C]
  [TopologicalSpace X] [ChartedSpace (Space n) X] [IsManifold (modelWithCorners n) ∞ X]
  (G : Operations B C) [G.Laws] (SG : G.Geometry (n := m))
  (p : X → B) (hp : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners m) ∞ p)

abbrev SourceArrow := Model hp.contMDiff SG.source_etale

def sourceArrowTarget (z : SourceArrow G SG p hp) : B := G.target z.val.2

theorem sourceArrowTarget_etale : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners m) ∞
    (sourceArrowTarget G SG p hp) := fun z =>
  (model_second_localDiffeomorph hp SG.source_etale z).comp (modelWithCorners m) B
    (SG.target_etale z.val.2)

abbrev Arrow := Model (sourceArrowTarget_etale G SG p hp).contMDiff hp

instance arrowTopology : TopologicalSpace (Arrow G SG p hp) :=
  modelTopology (sourceArrowTarget_etale G SG p hp).contMDiff hp
instance arrowCharts : ChartedSpace (Space n) (Arrow G SG p hp) :=
  modelCharts (sourceArrowTarget_etale G SG p hp).contMDiff hp
instance arrowManifold : IsManifold (modelWithCorners n) ∞ (Arrow G SG p hp) :=
  modelManifold (sourceArrowTarget_etale G SG p hp).contMDiff hp

def source (a : Arrow G SG p hp) : X := a.val.1.val.1
def target (a : Arrow G SG p hp) : X := a.val.2
def middle (a : Arrow G SG p hp) : C := a.val.1.val.2

theorem source_eq (a : Arrow G SG p hp) : p (source G SG p hp a) = G.source (middle G SG p hp a) := a.val.1.property
theorem target_eq (a : Arrow G SG p hp) : G.target (middle G SG p hp a) = p (target G SG p hp a) := a.property

def arrow (x : X) (a : C) (y : X) (hx : p x = G.source a) (hy : G.target a = p y) : Arrow G SG p hp :=
  ⟨(⟨(x,a),hx⟩,y),hy⟩

@[ext] theorem arrow_ext {a b : Arrow G SG p hp}
    (hs : source G SG p hp a = source G SG p hp b)
    (hm : middle G SG p hp a = middle G SG p hp b)
    (ht : target G SG p hp a = target G SG p hp b) : a = b :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hs hm)) ht)

def operations : Operations X (Arrow G SG p hp) where
  source := source G SG p hp
  target := target G SG p hp
  unit x := arrow G SG p hp x (G.unit (p x)) x
    (Operations.Laws.unit_source (G := G) _).symm (Operations.Laws.unit_target (G := G) _)
  inverse a := arrow G SG p hp (target G SG p hp a) (G.inverse (middle G SG p hp a))
    (source G SG p hp a)
    (a.property.symm.trans (Operations.Laws.inverse_source (G := G) _).symm)
    ((Operations.Laws.inverse_target (G := G) _).trans a.val.1.property.symm)
  composition q := arrow G SG p hp (source G SG p hp q.val.1)
    (G.comp (middle G SG p hp q.val.1) (middle G SG p hp q.val.2)
      (q.val.1.property.trans ((congrArg p q.property).trans q.val.2.val.1.property)))
    (target G SG p hp q.val.2)
    (q.val.1.val.1.property.trans (Operations.Laws.comp_source (G := G) _ _ _).symm)
    ((Operations.Laws.comp_target (G := G) _ _ _).trans q.val.2.property)

instance laws : (operations G SG p hp).Laws where
  unit_source _ := rfl
  unit_target _ := rfl
  inverse_source _ := rfl
  inverse_target _ := rfl
  comp_source _ _ _ := rfl
  comp_target _ _ _ := rfl
  id_comp a := by
    refine arrow_ext G SG p hp ?_ ?_ ?_
    · rfl
    rotate_left
    · rfl
    change G.comp (G.unit (p (source G SG p hp a))) (middle G SG p hp a) _ = _
    simpa only [← source_eq G SG p hp a] using Operations.Laws.id_comp (G := G) (middle G SG p hp a)
  comp_id a := by
    refine arrow_ext G SG p hp ?_ ?_ ?_
    · rfl
    rotate_left
    · rfl
    change G.comp (middle G SG p hp a) (G.unit (p (target G SG p hp a))) _ = _
    simpa only [target_eq G SG p hp a] using Operations.Laws.comp_id (G := G) (middle G SG p hp a)
  inv_comp a := by
    refine arrow_ext G SG p hp ?_ ?_ ?_
    · rfl
    rotate_left
    · rfl
    change G.comp (G.inverse (middle G SG p hp a)) (middle G SG p hp a) _ = _
    change G.comp (G.inverse (middle G SG p hp a)) (middle G SG p hp a) _ = G.unit (p (target G SG p hp a))
    simpa only [target_eq G SG p hp a] using Operations.Laws.inv_comp (G := G) (middle G SG p hp a)
  comp_inv a := by
    refine arrow_ext G SG p hp ?_ ?_ ?_
    · rfl
    rotate_left
    · rfl
    change G.comp (middle G SG p hp a) (G.inverse (middle G SG p hp a)) _ = _
    change G.comp (middle G SG p hp a) (G.inverse (middle G SG p hp a)) _ = G.unit (p (source G SG p hp a))
    simpa only [← source_eq G SG p hp a] using Operations.Laws.comp_inv (G := G) (middle G SG p hp a)
  assoc a b c hab hbc := by
    refine arrow_ext G SG p hp ?_ ?_ ?_
    · rfl
    rotate_left
    · rfl
    exact Operations.Laws.assoc (G := G) (middle G SG p hp a) (middle G SG p hp b) (middle G SG p hp c) _ _

theorem source_etale : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ (source G SG p hp) :=
  fun a => (model_first_localDiffeomorph (sourceArrowTarget_etale G SG p hp).contMDiff hp a).comp
    (modelWithCorners n) X (model_first_localDiffeomorph hp.contMDiff SG.source_etale a.val.1)

theorem target_etale : IsLocalDiffeomorph (modelWithCorners n) (modelWithCorners n) ∞ (target G SG p hp) :=
  model_second_localDiffeomorph (sourceArrowTarget_etale G SG p hp) hp

theorem middle_smooth : ContMDiff (modelWithCorners n) (modelWithCorners m) ∞ (middle G SG p hp) :=
  (model_second_smooth hp.contMDiff SG.source_etale).comp
    (sheets (sourceArrowTarget_etale G SG p hp).contMDiff hp).smooth_proj

variable {d : ℕ} {Z : Type} [TopologicalSpace Z] [ChartedSpace (Space d) Z]
theorem lift_smooth (u : Z → X) (a : Z → C) (v : Z → X)
    (hs : ∀ z, p (u z) = G.source (a z)) (ht : ∀ z, G.target (a z) = p (v z))
    (hu : ContMDiff (modelWithCorners d) (modelWithCorners n) ∞ u)
    (ha : ContMDiff (modelWithCorners d) (modelWithCorners m) ∞ a)
    (hv : ContMDiff (modelWithCorners d) (modelWithCorners n) ∞ v) :
    ContMDiff (modelWithCorners d) (modelWithCorners n) ∞
      (fun z => arrow G SG p hp (u z) (a z) (v z) (hs z) (ht z)) :=
  modelLift_smooth (sourceArrowTarget_etale G SG p hp).contMDiff hp
    (fun z => (⟨(u z,a z),hs z⟩ : SourceArrow G SG p hp)) v ht
    (modelLift_smooth hp.contMDiff SG.source_etale u a hs hu ha.continuous) hv.continuous

theorem unit_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (operations G SG p hp).unit :=
  lift_smooth G SG p hp id (G.unit ∘ p) id _ _ contMDiff_id (SG.unit_smooth.comp hp.contMDiff) contMDiff_id

theorem inverse_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞ (operations G SG p hp).inverse :=
  lift_smooth G SG p hp (target G SG p hp) (G.inverse ∘ middle G SG p hp) (source G SG p hp) _ _
    (target_etale G SG p hp).contMDiff (SG.inverse_smooth.comp (middle_smooth G SG p hp))
    (source_etale G SG p hp).contMDiff

abbrev Composable := Model (target_etale G SG p hp).contMDiff (source_etale G SG p hp)

def composableMiddle (q : Composable G SG p hp) : SG.Composable :=
  ⟨(middle G SG p hp q.val.1,middle G SG p hp q.val.2),
    q.val.1.property.trans ((congrArg p q.property).trans q.val.2.val.1.property)⟩

theorem composableMiddle_smooth : ContMDiff (modelWithCorners n) (modelWithCorners m) ∞
    (composableMiddle G SG p hp) :=
  modelLift_smooth SG.target_etale.contMDiff SG.source_etale
    (fun q : Composable G SG p hp => middle G SG p hp q.val.1)
    (fun q => middle G SG p hp q.val.2) _
    ((middle_smooth G SG p hp).comp (sheets (target_etale G SG p hp).contMDiff (source_etale G SG p hp)).smooth_proj)
    ((middle_smooth G SG p hp).continuous.comp
      (model_second_smooth (target_etale G SG p hp).contMDiff (source_etale G SG p hp)).continuous)

theorem composition_smooth : ContMDiff (modelWithCorners n) (modelWithCorners n) ∞
    (fun q : Composable G SG p hp => (operations G SG p hp).composition q) :=
  lift_smooth G SG p hp (fun q : Composable G SG p hp => source G SG p hp q.val.1)
    (fun q => G.composition (composableMiddle G SG p hp q)) (fun q => target G SG p hp q.val.2) _ _
    ((source_etale G SG p hp).contMDiff.comp
      (sheets (target_etale G SG p hp).contMDiff (source_etale G SG p hp)).smooth_proj)
    (SG.composition_smooth.comp (composableMiddle_smooth G SG p hp))
    ((target_etale G SG p hp).contMDiff.comp
      (model_second_smooth (target_etale G SG p hp).contMDiff (source_etale G SG p hp)))

theorem geometry : (operations G SG p hp).Geometry (n := n) where
  target_etale := target_etale G SG p hp
  unit_smooth := unit_smooth G SG p hp
  inverse_smooth := inverse_smooth G SG p hp
  composition_smooth := composition_smooth G SG p hp

/-- The cover functor remembers the actual middle arrow. -/
def projection : Functor (m := n) (n := m) (operations G SG p hp) G where
  obj := p
  map := middle G SG p hp
  obj_smooth := hp.contMDiff
  map_smooth := middle_smooth G SG p hp
  source a := (source_eq G SG p hp a).symm
  target a := target_eq G SG p hp a
  unit _ := rfl
  composition _ _ _ := rfl

/-- The cover functor preserves all arrows between fixed lifted endpoints. -/
def projection_fullyFaithful : (projection G SG p hp).toFunctor.FullyFaithful where
  preimage {x y} a := ⟨arrow G SG p hp x a.val y a.property.1.symm a.property.2,rfl,rfl⟩
  map_preimage _ := rfl
  preimage_map a := by
    apply Subtype.ext
    refine arrow_ext G SG p hp ?_ rfl ?_
    · exact a.property.1.symm
    · exact a.property.2.symm

end SquareKit.SmoothNativeGroupoid.Pullback
