import Applications.Geometry.UnpointedMonoidSheaf

/-! # Restricted unpointed monoid geometry

Ordinary locally affine CommMonCat-valued schemes are equivalent to locally
zero-adjoined pointed schemes with stalkwise zero-reflecting maps. Native
sheafification adjoins zero; germwise nonzero sections recover the ordinary
sheaf. Both comparisons, open-cover compatibility, and the equivalent affine
refinement condition follow from actual stalk maps and principal charts.
-/

noncomputable section
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open PointedMonoidAlgebra
universe u
namespace UnpointedMonoidScheme

abbrev Space := SheafedSpace.{u + 1, u, u} CommMonCat.{u}

/-- Sheafified zero adjoining on an ordinary monoidal space. -/
def zeroObj (X : Space.{u}) : PointedMonoidScheme.Space.{u} where
  carrier := X.carrier
  presheaf := ((UnpointedMonoidSheafification.adjoinZero X.carrier).obj X.sheaf).presheaf
  IsSheaf := ((UnpointedMonoidSheafification.adjoinZero X.carrier).obj X.sheaf).property

/-- Apply zero adjoining to the section map, then include it in the target
sheafification. This is defined for actual native sheafed-space maps. -/
def rawMap {X Y : Space.{u}} (f : X ⟶ Y) :
    Y.presheaf ⋙ UnpointedMonoidComparison.adjoinZero ⟶
      (Opens.map f.hom.base).op ⋙ (zeroObj X).presheaf :=
  whiskerRight f.hom.c UnpointedMonoidComparison.adjoinZero ≫
    whiskerLeft (Opens.map f.hom.base).op (UnpointedMonoidSheafification.unit X.carrier X.sheaf)

/-- The sheafification universal property constructs the map on sheaves. -/
def zeroMap {X Y : Space.{u}} (f : X ⟶ Y) : zeroObj X ⟶ zeroObj Y :=
  InducedCategory.homMk {
    base := f.hom.base
    c := ((UnpointedMonoidSheafification.homEquiv Y.carrier Y.sheaf
      ((TopCat.Sheaf.pushforward PointedCommMonCat f.hom.base).obj (zeroObj X).sheaf)).symm
        (rawMap f)).hom }

theorem zeroMap_fac {X Y : Space.{u}} (f : X ⟶ Y) :
    UnpointedMonoidSheafification.unit Y.carrier Y.sheaf ≫ (zeroMap f).hom.c = rawMap f :=
  (UnpointedMonoidSheafification.homEquiv Y.carrier Y.sheaf
      ((TopCat.Sheaf.pushforward PointedCommMonCat f.hom.base).obj (zeroObj X).sheaf)).apply_symm_apply _

/-- Maps out of a sheafified object are determined by the raw section map. -/
theorem sheafification_hom_ext (X : TopCat.{u}) (F : TopCat.Sheaf CommMonCat.{u} X)
    (G : TopCat.Sheaf PointedCommMonCat.{u} X)
    (f g : ((UnpointedMonoidSheafification.adjoinZero X).obj F).presheaf ⟶ G.presheaf)
    (h : UnpointedMonoidSheafification.unit X F ≫ f = UnpointedMonoidSheafification.unit X F ≫ g) :
    f = g := by
  have e : (⟨f⟩ : (UnpointedMonoidSheafification.adjoinZero X).obj F ⟶ G) = ⟨g⟩ :=
    (UnpointedMonoidSheafification.homEquiv X F G).injective h
  exact congrArg (fun z => z.hom) e

@[simp] theorem zeroMap_id (X : Space.{u}) : zeroMap (𝟙 X) = 𝟙 (zeroObj X) := by
  apply SheafedSpace.ext (zeroMap (𝟙 X)) (𝟙 (zeroObj X)) rfl
  erw [eqToHom_refl, whiskerRight_id, Category.comp_id]
  apply sheafification_hom_ext X.carrier X.sheaf (zeroObj X).sheaf
  erw [zeroMap_fac]
  apply NatTrans.ext
  funext U
  change UnpointedMonoidComparison.adjoinZero.map (𝟙 (X.presheaf.obj U)) ≫
    (UnpointedMonoidSheafification.unit X.carrier X.sheaf).app U =
      (UnpointedMonoidSheafification.unit X.carrier X.sheaf).app U ≫ 𝟙 _
  simp
  exact Category.id_comp _

@[reassoc] theorem zeroMap_fac_app {X Y : Space.{u}} (f : X ⟶ Y) (U : (Opens Y.carrier)ᵒᵖ) :
    (UnpointedMonoidSheafification.unit Y.carrier Y.sheaf).app U ≫ (zeroMap f).hom.c.app U =
      UnpointedMonoidComparison.adjoinZero.map (f.hom.c.app U) ≫
        (UnpointedMonoidSheafification.unit X.carrier X.sheaf).app
          ((Opens.map f.hom.base).op.obj U) :=
  congrArg (fun t => t.app U) (zeroMap_fac f)

@[simp] theorem zeroMap_comp {X Y Z : Space.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    zeroMap (f ≫ g) = zeroMap f ≫ zeroMap g := by
  apply SheafedSpace.ext (zeroMap (f ≫ g)) (zeroMap f ≫ zeroMap g) rfl
  erw [eqToHom_refl, whiskerRight_id, Category.comp_id]
  apply sheafification_hom_ext Z.carrier Z.sheaf
    ((TopCat.Sheaf.pushforward PointedCommMonCat (f.hom.base ≫ g.hom.base)).obj (zeroObj X).sheaf)
  erw [zeroMap_fac]
  apply NatTrans.ext
  funext U
  change UnpointedMonoidComparison.adjoinZero.map
      (g.hom.c.app U ≫ f.hom.c.app ((Opens.map g.hom.base).op.obj U)) ≫
      (UnpointedMonoidSheafification.unit X.carrier X.sheaf).app
        ((Opens.map f.hom.base).op.obj ((Opens.map g.hom.base).op.obj U)) =
    (UnpointedMonoidSheafification.unit Z.carrier Z.sheaf).app U ≫
      (zeroMap g).hom.c.app U ≫ (zeroMap f).hom.c.app ((Opens.map g.hom.base).op.obj U)
  erw [← Category.assoc, zeroMap_fac_app]
  erw [Category.assoc, zeroMap_fac_app]
  erw [Functor.map_comp, Category.assoc]

/-- Sheafified zero adjoining is a functor on actual monoidal spaces and all their maps. -/
def zeroFunctor : Space.{u} ⥤ PointedMonoidScheme.Space.{u} where
  obj := zeroObj
  map := zeroMap
  map_id := zeroMap_id
  map_comp := zeroMap_comp

def stalkIso (X : Space.{u}) (x : X) : (zeroObj X).presheaf.stalk x ≅
    UnpointedMonoidComparison.adjoinZero.obj (X.presheaf.stalk x) :=
  UnpointedMonoidSheafification.stalkIso X.carrier X.sheaf x

/-- Naturality identifies actual stalk maps, not just their isomorphism classes. -/
theorem stalkMap_naturality {X Y : Space.{u}} (f : X ⟶ Y) (x : X) :
    (zeroMap f).hom.stalkMap x ≫ (stalkIso X x).hom =
      (stalkIso Y (f.hom.base x)).hom ≫ UnpointedMonoidComparison.adjoinZero.map (f.hom.stalkMap x) := by
  let u := (TopCat.Presheaf.stalkFunctor PointedCommMonCat (f.hom.base x)).map
    (UnpointedMonoidSheafification.unit Y.carrier Y.sheaf)
  have : IsIso u := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso
    (X := Y.carrier) (f.hom.base x) PointedCommMonCat
    (Y.presheaf ⋙ UnpointedMonoidComparison.adjoinZero)
  apply (cancel_epi u).mp
  apply TopCat.Presheaf.stalk_hom_ext (Y.presheaf ⋙ UnpointedMonoidComparison.adjoinZero)
  intro U hxU
  change _ ≫ (u ≫ _ ≫ _) = _ ≫ (u ≫ _ ≫ _)
  dsimp only [u]
  erw [TopCat.Presheaf.stalkFunctor_map_germ_assoc,
    TopCat.Presheaf.stalkFunctor_map_germ_assoc]
  erw [PresheafedSpace.stalkMap_germ_assoc (zeroMap f).hom U x hxU]
  erw [← Category.assoc, zeroMap_fac_app]
  change (_ ≫ _) ≫ _ ≫ (UnpointedMonoidSheafification.stalkIso X.carrier X.sheaf x).hom =
    _ ≫ _ ≫ (UnpointedMonoidSheafification.stalkIso Y.carrier Y.sheaf (f.hom.base x)).hom ≫ _
  erw [Category.assoc, UnpointedMonoidSheafification.stalkIso_germ,
    UnpointedMonoidSheafification.stalkIso_germ_assoc]
  erw [← Functor.map_comp, ← PresheafedSpace.stalkMap_germ f.hom U x hxU, Functor.map_comp]
  rfl

/-- Every map induced from ordinary monoids reflects the new zero on every stalk. -/
theorem zeroMap_reflectsZero {X Y : Space.{u}} (f : X ⟶ Y) (x : X) :
    UnpointedMonoidComparison.ReflectsZero ((zeroMap f).hom.stalkMap x) := by
  intro a ha
  let e := UnpointedMonoidComparison.isoMulEquiv (stalkIso Y (f.hom.base x))
  apply e.injective
  change (stalkIso Y (f.hom.base x)).hom a = (stalkIso Y (f.hom.base x)).hom 0
  rw [map_zero]
  apply UnpointedMonoidComparison.map_reflectsZero (f.hom.stalkMap x).hom
  have h := congrArg (fun k => k a) (stalkMap_naturality f x)
  change (stalkIso X x).hom ((zeroMap f).hom.stalkMap x a) =
    WithZero.map' (f.hom.stalkMap x).hom ((stalkIso Y (f.hom.base x)).hom a) at h
  rw [ha, map_zero] at h
  exact h.symm

/-- Locality is imposed on the actual ordinary stalk maps. -/
def IsLocal {X Y : Space.{u}} (f : X ⟶ Y) : Prop :=
  ∀ x : X, IsLocalHom (f.hom.stalkMap x).hom

theorem zeroMap_isLocal {X Y : Space.{u}} (f : X ⟶ Y) (hf : IsLocal f) :
    PointedMonoidScheme.IsLocal (zeroMap f) := by
  intro x
  let := hf x
  constructor
  intro a ha
  have h := congrArg (fun k => k a) (stalkMap_naturality f x)
  change (stalkIso X x).hom ((zeroMap f).hom.stalkMap x a) =
    WithZero.map' (f.hom.stalkMap x).hom ((stalkIso Y (f.hom.base x)).hom a) at h
  have hu : IsUnit (WithZero.map' (f.hom.stalkMap x).hom ((stalkIso Y (f.hom.base x)).hom a)) :=
    h ▸ ha.map (UnpointedMonoidComparison.isoMulEquiv (stalkIso X x))
  have hv := hu.of_map (WithZero.map' (f.hom.stalkMap x).hom) _
  let e := UnpointedMonoidComparison.isoMulEquiv (stalkIso Y (f.hom.base x))
  have hv' : IsUnit (e a) := hv
  have hv'' : IsUnit (e.symm (e a)) := hv'.map e.symm
  erw [e.symm_apply_apply] at hv''
  exact hv''

/-- Open immersions remain open immersions after sheafified zero adjoining. -/
instance zeroMap_openImmersion {X Y : Space.{u}} (f : X ⟶ Y) [SheafedSpace.IsOpenImmersion f] :
    SheafedSpace.IsOpenImmersion (zeroMap f) := by
  have H (x : X) : IsIso ((zeroMap f).hom.stalkMap x) := by
    apply (isIso_comp_right_iff _ (stalkIso X x).hom).mp
    rw [stalkMap_naturality]
    have : IsIso (f.hom.stalkMap x) := PresheafedSpace.IsOpenImmersion.stalk_iso f.hom x
    exact (stalkIso Y (f.hom.base x) ≪≫
      UnpointedMonoidComparison.adjoinZero.mapIso (asIso (f.hom.stalkMap x))).isIso_hom
  exact SheafedSpace.IsOpenImmersion.of_stalk_iso (zeroMap f)
    (inferInstance : SheafedSpace.IsOpenImmersion f).base_open (H := H)

/-- Open immersions have invertible, hence local, ordinary stalk maps. -/
theorem isLocal_of_openImmersion {X Y : Space.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f] : IsLocal f := by
  intro x
  let e := asIso (f.hom.stalkMap x)
  constructor
  intro a ha
  have hi := ha.map e.inv.hom
  have he : e.inv (e.hom a) = a := congrArg (fun h => h a) e.hom_inv_id
  exact he ▸ hi

theorem isLocal_comp {X Y Z : Space.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsLocal f) (hg : IsLocal g) : IsLocal (f ≫ g) := by
  intro x
  have : IsLocalHom (f.hom.stalkMap x).hom := hf x
  have : IsLocalHom (g.hom.stalkMap (f.hom.base x)).hom := hg (f.hom.base x)
  constructor
  intro a ha
  have heq := PresheafedSpace.stalkMap.comp f.hom g.hom x
  change (f ≫ g).hom.stalkMap x = _ at heq
  have hval := congrArg (fun h => h a) heq
  have hunit : IsUnit (f.hom.stalkMap x (g.hom.stalkMap (f.hom.base x) a)) := hval ▸ ha
  exact @IsLocalHom.map_nonunit _ _ _ _ _ _ _ (hg (f.hom.base x)) a
    (@IsLocalHom.map_nonunit _ _ _ _ _ _ _ (hf x) _ hunit)

/-- Ordinary monoid schemes admit actual ordinary affine charts. -/
def LocallyAffine (X : Space.{u}) : Prop :=
  ∀ x : X, ∃ (M : CommMonCat.{u}) (f : UnpointedMonoidSheaf.sheafedSpace M ⟶ X),
    SheafedSpace.IsOpenImmersion f ∧ x ∈ Set.range f.hom.base

/-- The pointed object image is locally zero-adjoined. -/
def LocallyZeroAdjoined (X : PointedMonoidScheme.Space.{u}) : Prop :=
  ∀ x : X, ∃ (M : CommMonCat.{u}) (f : PointedMonoidSheaf.sheafedSpace (WithZero M) ⟶ X),
    SheafedSpace.IsOpenImmersion f ∧ x ∈ Set.range f.hom.base

theorem LocallyZeroAdjoined.locallyAffine {X : PointedMonoidScheme.Space.{u}}
    (h : LocallyZeroAdjoined X) : PointedMonoidScheme.LocallyAffine X := by
  intro x
  obtain ⟨M, f, hf, hx⟩ := h x
  exact ⟨PointedCommMonCat.of (WithZero M), f, hf, hx⟩

theorem locallyZeroAdjoined_zeroObj {X : Space.{u}} (h : LocallyAffine X) :
    LocallyZeroAdjoined (zeroObj X) := by
  intro x
  obtain ⟨M, f, hf, p, hp⟩ := h x
  let := hf
  let e : PointedMonoidSheaf.sheafedSpace (WithZero M) ≅
      zeroObj (UnpointedMonoidSheaf.sheafedSpace M) := UnpointedMonoidSheaf.affineSpaceIso M
  have : SheafedSpace.IsOpenImmersion e.hom := inferInstance
  have : SheafedSpace.IsOpenImmersion (zeroMap f) := inferInstance
  refine ⟨M, e.hom ≫ zeroMap f, inferInstance, UnpointedMonoidComparison.primeEquiv p, ?_⟩
  change f.hom.base ((UnpointedMonoidComparison.primeEquiv).symm
    (UnpointedMonoidComparison.primeEquiv p)) = x
  erw [Equiv.symm_apply_apply]
  exact hp

structure Scheme where
  toSheafedSpace : Space.{u}
  locallyAffine : LocallyAffine toSheafedSpace

namespace Scheme
instance : CoeSort Scheme.{u} (Type u) := ⟨fun X => X.toSheafedSpace⟩

@[ext] structure Hom (X Y : Scheme.{u}) where
  toHom : X.toSheafedSpace ⟶ Y.toSheafedSpace
  isLocal : IsLocal toHom

instance : Category Scheme.{u} where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.toSheafedSpace, isLocal_of_openImmersion _⟩
  comp f g := ⟨f.toHom ≫ g.toHom, isLocal_comp f.isLocal g.isLocal⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

def affine (M : CommMonCat.{u}) : Scheme where
  toSheafedSpace := UnpointedMonoidSheaf.sheafedSpace M
  locallyAffine x := ⟨M, 𝟙 _, inferInstance, x, rfl⟩

/-- The scheme functor is induced from actual sheafification maps. -/
def adjoinZero : Scheme.{u} ⥤ PointedMonoidScheme.Scheme.{u} where
  obj X := ⟨zeroObj X.toSheafedSpace,
    (locallyZeroAdjoined_zeroObj X.locallyAffine).locallyAffine⟩
  map f := ⟨zeroMap f.toHom, zeroMap_isLocal f.toHom f.isLocal⟩
  map_id _X := PointedMonoidScheme.Scheme.Hom.ext (zeroMap_id _)
  map_comp _f _g := PointedMonoidScheme.Scheme.Hom.ext (zeroMap_comp _ _)
end Scheme

/-- On a zero-adjoined affine chart, nonzero fractional values persist on a
neighborhood. Ordinary monoids may themselves have an absorbing element. -/
theorem affine_nonzero_near (M : CommMonCat.{u})
    (U : Opens (PointedMonoidSheaf.space (WithZero M)))
    (s : PointedMonoidSheaf.Sections (WithZero M) U)
    (p : U) (hp : s.val p ≠ 0) :
    ∃ (V : Opens (PointedMonoidSheaf.space (WithZero M))) (i : V ⟶ U),
      p.val ∈ V ∧ ∀ q : V, s.val ⟨q.val, i.le q.property⟩ ≠ 0 := by
  obtain ⟨V, hpV, i, a, b, hb, he⟩ := s.property p
  change ∀ q : V, s.val ⟨q.val, i.le q.property⟩ =
    (Localization.monoidOf q.val.complement).mk' a ⟨b, hb q⟩ at he
  have ha : a ≠ 0 := by
    intro ha
    apply hp
    erw [he ⟨p.val, hpV⟩, ha, Submonoid.LocalizationMap.mk'_zero]
  refine ⟨V, i, hpV, ?_⟩
  intro q hq
  erw [he q, Submonoid.LocalizationMap.mk'_eq_zero_iff] at hq
  obtain ⟨c, hc⟩ := hq
  rcases mul_eq_zero.mp hc with hc | hc
  · exact c.property (hc ▸ q.val.zero_mem')
  · exact ha hc

theorem affine_germ_ne_zero_iff {A : Type u} [CommMonoidWithZero A]
    (U : Opens (PointedMonoidSheaf.space A)) (s : PointedMonoidSheaf.Sections A U)
    (p : U) : (PointedMonoidSheaf.presheaf A).germ U p.val p.property s ≠ 0 ↔ s.val p ≠ 0 := by
  have he := PointedMonoidSheaf.stalkEquiv_germ A U p.val p.property s
  constructor
  · intro h hz
    apply h
    apply (PointedMonoidSheaf.stalkEquiv A p.val).injective
    rw [map_zero]
    exact he.trans hz
  · intro h hz
    apply h
    rw [← he]
    erw [hz, map_zero]

/-- The restricted pointed objects retain the full intrinsic scheme and a local
presentation property, without choosing an atlas. -/
structure ZeroAdjoinedScheme where
  toScheme : PointedMonoidScheme.Scheme.{u}
  locallyZeroAdjoined : LocallyZeroAdjoined toScheme.toSheafedSpace

namespace ZeroAdjoinedScheme
instance : CoeSort ZeroAdjoinedScheme.{u} (Type u) := ⟨fun X => X.toScheme⟩

/-- Local zero-adjoined charts imply the absence of zero divisors on stalks. -/
instance stalk_noZeroDivisors (X : ZeroAdjoinedScheme.{u}) (x : X) :
    NoZeroDivisors (X.toScheme.toSheafedSpace.presheaf.stalk x) := by
  obtain ⟨M, f, hf, p, rfl⟩ := X.locallyZeroAdjoined x
  let := hf
  let e := (UnpointedMonoidComparison.isoMulEquiv (asIso (f.hom.stalkMap p))).trans
    ((PointedMonoidSheaf.stalkEquiv (WithZero M) p).trans
      (UnpointedMonoidComparison.pointedPrimeLocalizationEquiv p))
  exact e.injective.noZeroDivisors e (map_zero e) (map_mul e)

/-- Every nonzero germ has a neighborhood on which all germs are nonzero.
This follows from actual affine charts and their fraction presentations. -/
theorem nonzero_germ_near (X : ZeroAdjoinedScheme.{u}) (U : Opens X)
    (s : X.toScheme.toSheafedSpace.presheaf.obj (op U)) (x : U)
    (hx : X.toScheme.toSheafedSpace.presheaf.germ U x.val x.property s ≠ 0) :
    ∃ (V : Opens X) (i : V ⟶ U), x.val ∈ V ∧
      ∀ (y : V), X.toScheme.toSheafedSpace.presheaf.germ U y.val (i.le y.property) s ≠ 0 := by
  rcases x with ⟨x, hxU⟩
  obtain ⟨M, f, hf, p, rfl⟩ := X.locallyZeroAdjoined x
  let := hf
  let W : Opens (PointedMonoidSheaf.space (WithZero M)) := (Opens.map f.hom.base).obj U
  have hpW : p ∈ W := hxU
  let t : PointedMonoidSheaf.Sections (WithZero M) W := f.hom.c.app (op U) s
  have htp : t.val ⟨p, hpW⟩ ≠ 0 := by
    apply (affine_germ_ne_zero_iff W t ⟨p, hpW⟩).mp
    intro hz
    have he := congrArg (fun k => k s) (PresheafedSpace.stalkMap_germ f.hom U p hpW)
    have hz' : f.hom.stalkMap p (X.toScheme.toSheafedSpace.presheaf.germ U (f.hom.base p) hpW s) = 0 :=
      he.trans hz
    exact hx ((ConcreteCategory.bijective_of_isIso (f.hom.stalkMap p)).injective
      (hz'.trans (map_zero _).symm))
  obtain ⟨V, i, hpV, hv⟩ := affine_nonzero_near M W t ⟨p, hpW⟩ htp
  have hfo : Topology.IsOpenEmbedding f.hom.base := hf.base_open
  let O : Opens X := ⟨f.hom.base '' V.carrier, by
    exact hfo.isOpenMap V.carrier V.isOpen⟩
  have hOU : O ≤ U := by
    rintro y ⟨q, hq, rfl⟩
    exact i.le hq
  refine ⟨O, homOfLE hOU, ⟨p, hpV, rfl⟩, ?_⟩
  rintro ⟨y, q, hq, rfl⟩ hy
  have htq := (affine_germ_ne_zero_iff W t ⟨q, i.le hq⟩).mpr (hv ⟨q, hq⟩)
  apply htq
  have he := congrArg (fun k => k s) (PresheafedSpace.stalkMap_germ f.hom U q (i.le hq))
  apply he.symm.trans
  change f.hom.stalkMap q (X.toScheme.toSheafedSpace.presheaf.germ U (f.hom.base q) (i.le hq) s) = 0
  have hy' : X.toScheme.toSheafedSpace.presheaf.germ U (f.hom.base q) (i.le hq) s = 0 := hy
  rw [hy', map_zero]

/-- Ordinary sections are those nonzero at every germ. The empty open has its
unique section; no global nonzero condition is imposed there. -/
def sectionsSubmonoid (X : ZeroAdjoinedScheme.{u}) (U : Opens X) :
    Submonoid (X.toScheme.toSheafedSpace.presheaf.obj (op U)) where
  carrier := {s | ∀ (x : X) (hx : x ∈ U),
    X.toScheme.toSheafedSpace.presheaf.germ U x hx s ≠ 0}
  one_mem' := by
    intro x hx
    rw [map_one]
    exact one_ne_zero
  mul_mem' := by
    intro a b ha hb x hx
    rw [map_mul]
    exact mul_ne_zero (ha x hx) (hb x hx)

def sections (X : ZeroAdjoinedScheme.{u}) (U : Opens X) := X.sectionsSubmonoid U
instance (X : ZeroAdjoinedScheme.{u}) (U : Opens X) : CommMonoid (X.sections U) :=
  inferInstanceAs (CommMonoid (X.sectionsSubmonoid U))

def restrict (X : ZeroAdjoinedScheme.{u}) {U V : Opens X} (i : U ⟶ V) :
    X.sections V →* X.sections U where
  toFun s := ⟨X.toScheme.toSheafedSpace.presheaf.map i.op s.val, by
    intro x hx
    rw [TopCat.Presheaf.germ_res_apply]
    exact s.property x (i.le hx)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

def presheaf (X : ZeroAdjoinedScheme.{u}) : X.toScheme.toSheafedSpace.carrier.Presheaf CommMonCat.{u} where
  obj U := CommMonCat.of (X.sections U.unop)
  map i := CommMonCat.ofHom (X.restrict i.unop)
  map_id U := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro s
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (X.toScheme.toSheafedSpace.presheaf.map_id U) s.val)
  map_comp i j := by
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro s
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom (X.toScheme.toSheafedSpace.presheaf.map_comp i j) s.val)
/-- Germwise nonzero sections glue in the native ordinary-monoid category. -/
theorem isSheaf (X : ZeroAdjoinedScheme.{u}) : X.presheaf.IsSheaf := by
  apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing X.presheaf).mpr
  intro ι U sf hc
  have hc' : X.toScheme.toSheafedSpace.presheaf.IsCompatible U (fun i => (sf i).val) := by
    intro i j
    exact congrArg Subtype.val (hc i j)
  obtain ⟨s, hs, hu⟩ := X.toScheme.toSheafedSpace.IsSheaf.isSheafUniqueGluing U
    (fun i => (sf i).val) hc'
  have hn : s ∈ X.sectionsSubmonoid (iSup U) := by
    intro x hx
    obtain ⟨i, hi⟩ := (Opens.mem_iSup).mp hx
    have he := congrArg (fun a => X.toScheme.toSheafedSpace.presheaf.germ (U i) x hi a) (hs i)
    erw [TopCat.Presheaf.germ_res_apply] at he
    exact he ▸ (sf i).property x hi
  refine ⟨⟨s, hn⟩, ?_, ?_⟩
  · intro i
    exact Subtype.ext (hs i)
  · intro t ht
    apply Subtype.ext
    apply hu t.val
    intro i
    exact congrArg Subtype.val (ht i)

def sheaf (X : ZeroAdjoinedScheme.{u}) :
    TopCat.Sheaf CommMonCat.{u} X.toScheme.toSheafedSpace.carrier := ⟨X.presheaf, X.isSheaf⟩

/-- The recovered ordinary monoidal space has the original carrier. -/
def ordinarySpace (X : ZeroAdjoinedScheme.{u}) : Space.{u} where
  carrier := X.toScheme.toSheafedSpace.carrier
  presheaf := X.presheaf
  IsSheaf := X.isSheaf

/-- Arrows in the comparison reflect the distinguished zero on actual stalks. -/
@[ext] structure Hom (X Y : ZeroAdjoinedScheme.{u}) where
  toHom : X.toScheme ⟶ Y.toScheme
  reflectsZero : ∀ x : X, UnpointedMonoidComparison.ReflectsZero (toHom.toHom.hom.stalkMap x)

instance : Category ZeroAdjoinedScheme.{u} where
  Hom X Y := Hom X Y
  id X := ⟨𝟙 X.toScheme, by
    intro x a ha
    have h := PresheafedSpace.stalkMap.id X.toScheme.toSheafedSpace.toPresheafedSpace x
    have hv := congrArg (fun k => k a) h
    exact hv.symm.trans ha⟩
  comp f g := ⟨f.toHom ≫ g.toHom, by
    intro x a ha
    have h := PresheafedSpace.stalkMap.comp f.toHom.toHom.hom g.toHom.toHom.hom x
    have hv := congrArg (fun k => k a) h
    apply g.reflectsZero (f.toHom.toHom.hom.base x)
    apply f.reflectsZero x
    exact hv ▸ ha⟩
  id_comp f := Hom.ext (Category.id_comp f.toHom)
  comp_id f := Hom.ext (Category.comp_id f.toHom)
  assoc f g h := Hom.ext (Category.assoc f.toHom g.toHom h.toHom)

/-- The section map restricts to the recovered ordinary sections precisely
because its stalk maps reflect zero. -/
def ordinarySectionMap {X Y : ZeroAdjoinedScheme.{u}} (f : X ⟶ Y) (U : Opens Y) :
    Y.sections U →* X.sections ((Opens.map f.toHom.toHom.hom.base).obj U) where
  toFun s := ⟨f.toHom.toHom.hom.c.app (op U) s.val, by
    intro x hx hz
    have h := PresheafedSpace.stalkMap_germ f.toHom.toHom.hom U x hx
    have hv := congrArg (fun k => k s.val) h
    apply s.property (f.toHom.toHom.hom.base x) hx
    apply f.reflectsZero x
    exact hv.symm ▸ hz⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)

/-- Recovery on actual sheafed-space maps uses the inherited section map. -/
def ordinaryMap {X Y : ZeroAdjoinedScheme.{u}} (f : X ⟶ Y) : X.ordinarySpace ⟶ Y.ordinarySpace :=
  InducedCategory.homMk {
    base := f.toHom.toHom.hom.base
    c := {
      app U := CommMonCat.ofHom (ordinarySectionMap f U.unop)
      naturality U V i := by
        apply CommMonCat.hom_ext
        apply MonoidHom.ext
        intro s
        apply Subtype.ext
        exact ConcreteCategory.congr_hom (f.toHom.toHom.hom.c.naturality i) s.val } }

@[simp] theorem ordinaryMap_id (X : ZeroAdjoinedScheme.{u}) : ordinaryMap (𝟙 X) = 𝟙 X.ordinarySpace := by
  apply SheafedSpace.ext (ordinaryMap (𝟙 X)) (𝟙 X.ordinarySpace) rfl
  erw [eqToHom_refl, whiskerRight_id, Category.comp_id]
  apply NatTrans.ext
  funext U
  rfl

@[simp] theorem ordinaryMap_comp {X Y Z : ZeroAdjoinedScheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ordinaryMap (f ≫ g) = ordinaryMap f ≫ ordinaryMap g := by
  apply SheafedSpace.ext (ordinaryMap (f ≫ g)) (ordinaryMap f ≫ ordinaryMap g) rfl
  erw [eqToHom_refl, whiskerRight_id, Category.comp_id]
  apply NatTrans.ext
  funext U
  rfl

/-- Recovery on monoidal spaces retains the actual section maps. -/
def ordinaryFunctor : ZeroAdjoinedScheme.{u} ⥤ Space.{u} where
  obj := ordinarySpace
  map := ordinaryMap
  map_id := ordinaryMap_id
  map_comp := ordinaryMap_comp

/-- Include recovered sections and send the newly adjoined zero to zero. -/
def rawRecovery (X : ZeroAdjoinedScheme.{u}) :
    X.presheaf ⋙ UnpointedMonoidComparison.adjoinZero ⟶ X.toScheme.toSheafedSpace.presheaf where
  app U := WithZero.lift' (X.sectionsSubmonoid U.unop).subtype
  naturality U V i := by
    apply MonoidWithZeroHom.ext
    intro a
    induction a using WithZero.recZeroCoe with
    | zero =>
      change 0 = X.toScheme.toSheafedSpace.presheaf.map i 0
      exact (map_zero _).symm
    | coe a => rfl

/-- Recovery has a canonical comparison map by native sheafification. -/
def recovery (X : ZeroAdjoinedScheme.{u}) :
    (UnpointedMonoidSheafification.adjoinZero X.toScheme.toSheafedSpace.carrier).obj X.sheaf ⟶
      X.toScheme.toSheafedSpace.sheaf :=
  (UnpointedMonoidSheafification.homEquiv _ X.sheaf X.toScheme.toSheafedSpace.sheaf).symm X.rawRecovery

theorem recovery_fac (X : ZeroAdjoinedScheme.{u}) :
    UnpointedMonoidSheafification.unit _ X.sheaf ≫ X.recovery.hom = X.rawRecovery :=
  (UnpointedMonoidSheafification.homEquiv _ X.sheaf X.toScheme.toSheafedSpace.sheaf).apply_symm_apply _

theorem rawRecovery_injective (X : ZeroAdjoinedScheme.{u}) (U : Opens X) (x : U) :
    Function.Injective (X.rawRecovery.app (op U)) := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero =>
    induction b using WithZero.recZeroCoe with
    | zero => rfl
    | coe b =>
      have he : b.val = 0 := h.symm
      have hn := b.property x.val x.property
      rw [he, map_zero] at hn
      exact (hn rfl).elim
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero =>
      have he : a.val = 0 := h
      have hn := a.property x.val x.property
      rw [he, map_zero] at hn
      exact (hn rfl).elim
    | coe b =>
      congr 1
      exact Subtype.ext h

/-- The canonical recovery comparison is injective on all native stalks. -/
theorem rawRecovery_stalk_injective (X : ZeroAdjoinedScheme.{u}) (x : X) : Function.Injective
    ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map X.rawRecovery) := by
  let F : X.toScheme.toSheafedSpace.carrier.Presheaf PointedCommMonCat :=
    X.presheaf ⋙ UnpointedMonoidComparison.adjoinZero
  intro a b h
  obtain ⟨U, hxU, a, rfl⟩ := F.exists_germ_eq a
  obtain ⟨V, hxV, b, rfl⟩ := F.exists_germ_eq b
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
    TopCat.Presheaf.stalkFunctor_map_germ_apply] at h
  obtain ⟨W, hxW, iU, iV, he⟩ := X.toScheme.toSheafedSpace.presheaf.germ_eq x hxU hxV _ _ h
  apply F.germ_ext W hxW iU iV
  apply X.rawRecovery_injective W ⟨x, hxW⟩
  simp only [← NatTrans.naturality_apply] at he
  exact he

/-- Every germ is either zero or comes from a germwise nonzero section. -/
theorem rawRecovery_stalk_surjective (X : ZeroAdjoinedScheme.{u}) (x : X) : Function.Surjective
    ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map X.rawRecovery) := by
  let F : X.toScheme.toSheafedSpace.carrier.Presheaf PointedCommMonCat :=
    X.presheaf ⋙ UnpointedMonoidComparison.adjoinZero
  intro a
  by_cases ha : a = 0
  · exact ⟨0, by rw [ha, map_zero]⟩
  obtain ⟨U, hxU, s, hs⟩ := X.toScheme.toSheafedSpace.presheaf.exists_germ_eq a
  have hn : X.toScheme.toSheafedSpace.presheaf.germ U x hxU s ≠ 0 := hs ▸ ha
  obtain ⟨V, i, hxV, hv⟩ := X.nonzero_germ_near U s ⟨x, hxU⟩ hn
  let t : X.sections V := ⟨X.toScheme.toSheafedSpace.presheaf.map i.op s, by
    intro y hy
    rw [TopCat.Presheaf.germ_res_apply]
    exact hv ⟨y, hy⟩⟩
  refine ⟨F.germ V x hxV (WithZero.coeMonoidHom t), ?_⟩
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  change X.toScheme.toSheafedSpace.presheaf.germ V x hxV
    (X.toScheme.toSheafedSpace.presheaf.map i.op s) = a
  rw [TopCat.Presheaf.germ_res_apply]
  exact hs

instance rawRecovery_stalk_isIso (X : ZeroAdjoinedScheme.{u}) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map X.rawRecovery) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨X.rawRecovery_stalk_injective x, X.rawRecovery_stalk_surjective x⟩

instance recovery_stalk_isIso (X : ZeroAdjoinedScheme.{u}) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map X.recovery.hom) := by
  let F := TopCat.Presheaf.stalkFunctor PointedCommMonCat x
  have hu : IsIso (F.map (UnpointedMonoidSheafification.unit _ X.sheaf)) :=
    TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x PointedCommMonCat
      (X.presheaf ⋙ UnpointedMonoidComparison.adjoinZero)
  apply (isIso_comp_left_iff (F.map (UnpointedMonoidSheafification.unit _ X.sheaf)) _).mp
  rw [← F.map_comp, X.recovery_fac]
  exact X.rawRecovery_stalk_isIso x

instance recovery_isIso (X : ZeroAdjoinedScheme.{u}) : IsIso X.recovery :=
  TopCat.Presheaf.isIso_of_stalkFunctor_map_iso X.recovery

/-- Sheafified zero adjoining recovers the original pointed sheaf, proved from
local fractions and native stalk maps. -/
def recoveryIso (X : ZeroAdjoinedScheme.{u}) :
    (UnpointedMonoidSheafification.adjoinZero X.toScheme.toSheafedSpace.carrier).obj X.sheaf ≅
      X.toScheme.toSheafedSpace.sheaf := asIso X.recovery

/-- Recovery preserves the carrier and recovers the actual pointed monoidal space. -/
def recoverySpaceIso (X : ZeroAdjoinedScheme.{u}) :
    zeroObj X.ordinarySpace ≅ X.toScheme.toSheafedSpace :=
  SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimageIso
    (PresheafedSpace.isoOfComponents (Iso.refl X.toScheme.toSheafedSpace.carrier)
      ((TopCat.Sheaf.forget PointedCommMonCat X.toScheme.toSheafedSpace.carrier).mapIso X.recoveryIso))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem recoverySpaceIso_inv_c (X : ZeroAdjoinedScheme.{u}) :
    X.recoverySpaceIso.inv.hom.c = X.recovery.hom := by
  apply NatTrans.ext
  funext U
  change (TopCat.Presheaf.toPushforwardOfIso (Iso.refl X.toScheme.toSheafedSpace.carrier) X.recovery.hom).app U = _
  rw [TopCat.Presheaf.toPushforwardOfIso_app]
  change (zeroObj X.ordinarySpace).presheaf.map (𝟙 U) ≫ X.recovery.hom.app U = _
  erw [(zeroObj X.ordinarySpace).presheaf.map_id U, Category.id_comp]

@[reassoc] theorem recovery_fac_app (X : ZeroAdjoinedScheme.{u}) (U : (Opens X)ᵒᵖ) :
    (UnpointedMonoidSheafification.unit _ X.sheaf).app U ≫ X.recovery.hom.app U = X.rawRecovery.app U :=
  congrArg (fun k => k.app U) X.recovery_fac

set_option backward.isDefEq.respectTransparency false in
/-- The recovered ordinary stalk adjoins zero to the original pointed stalk. -/
def stalkRecoveryIso (X : ZeroAdjoinedScheme.{u}) (x : X) :
    UnpointedMonoidComparison.adjoinZero.obj (X.presheaf.stalk x) ≅
      X.toScheme.toSheafedSpace.presheaf.stalk x := by
  have := X.rawRecovery_stalk_isIso x
  exact (UnpointedMonoidSheafification.rawStalkIso _ X.sheaf x).symm ≪≫
    asIso ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x).map X.rawRecovery)

set_option backward.isDefEq.respectTransparency false in
theorem stalkRecoveryIso_germ (X : ZeroAdjoinedScheme.{u}) (U : Opens X) (x : U)
    (s : X.sections U) :
    (X.stalkRecoveryIso x.val).hom (WithZero.coeMonoidHom (X.presheaf.germ U x.val x.property s)) =
      X.toScheme.toSheafedSpace.presheaf.germ U x.val x.property s.val := by
  have he := congrArg (fun k => k (WithZero.coeMonoidHom s))
    (UnpointedMonoidSheafification.rawStalkIso_germ _ X.sheaf U x.val x.property)
  change (UnpointedMonoidSheafification.rawStalkIso _ X.sheaf x.val).hom
    (TopCat.Presheaf.germ (X.presheaf ⋙ UnpointedMonoidComparison.adjoinZero) U x.val x.property (WithZero.coeMonoidHom s)) =
      WithZero.coeMonoidHom (X.presheaf.germ U x.val x.property s) at he
  rw [← he]
  change ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x.val).map X.rawRecovery)
    ((UnpointedMonoidSheafification.rawStalkIso _ X.sheaf x.val).inv
      ((UnpointedMonoidSheafification.rawStalkIso _ X.sheaf x.val).hom _)) = _
  rw [← ConcreteCategory.comp_apply, (UnpointedMonoidSheafification.rawStalkIso _ X.sheaf x.val).hom_inv_id]
  change ((TopCat.Presheaf.stalkFunctor PointedCommMonCat x.val).map X.rawRecovery)
    (TopCat.Presheaf.germ (X.presheaf ⋙ UnpointedMonoidComparison.adjoinZero) U x.val x.property
      (WithZero.coeMonoidHom s)) = _
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The stalk recovery isomorphisms commute with actual restricted maps. -/
theorem stalkRecoveryIso_naturality {X Y : ZeroAdjoinedScheme.{u}} (f : X ⟶ Y) (x : X) :
    UnpointedMonoidComparison.adjoinZero.map ((ordinaryMap f).hom.stalkMap x) ≫ (X.stalkRecoveryIso x).hom =
      (Y.stalkRecoveryIso (f.toHom.toHom.hom.base x)).hom ≫ f.toHom.toHom.hom.stalkMap x := by
  apply MonoidWithZeroHom.ext
  intro a
  induction a using WithZero.recZeroCoe with
  | zero =>
    change (X.stalkRecoveryIso x).hom (WithZero.map' ((ordinaryMap f).hom.stalkMap x).hom 0) =
      f.toHom.toHom.hom.stalkMap x ((Y.stalkRecoveryIso (f.toHom.toHom.hom.base x)).hom 0)
    simp only [map_zero]
  | coe a =>
    obtain ⟨U, hxU, s, rfl⟩ := Y.presheaf.exists_germ_eq a
    change f.toHom.toHom.hom.base x ∈ U at hxU
    change (X.stalkRecoveryIso x).hom
      (WithZero.coeMonoidHom ((ordinaryMap f).hom.stalkMap x (Y.presheaf.germ U _ hxU s))) = _
    have he := congrArg (fun k => k s) (PresheafedSpace.stalkMap_germ (ordinaryMap f).hom U x hxU)
    change (ordinaryMap f).hom.stalkMap x (Y.presheaf.germ U _ hxU s) =
      X.presheaf.germ ((Opens.map f.toHom.toHom.hom.base).obj U) x hxU (ordinarySectionMap f U s) at he
    rw [he]
    erw [X.stalkRecoveryIso_germ ((Opens.map f.toHom.toHom.hom.base).obj U) ⟨x, hxU⟩
      (ordinarySectionMap f U s)]
    change _ = f.toHom.toHom.hom.stalkMap x
      ((Y.stalkRecoveryIso (f.toHom.toHom.hom.base x)).hom (WithZero.coeMonoidHom (Y.presheaf.germ U _ hxU s)))
    erw [Y.stalkRecoveryIso_germ U ⟨f.toHom.toHom.hom.base x, hxU⟩ s]
    exact (congrArg (fun k => k s.val) (PresheafedSpace.stalkMap_germ f.toHom.toHom.hom U x hxU)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Recovered maps are local on their actual ordinary stalks. -/
theorem ordinaryMap_isLocal {X Y : ZeroAdjoinedScheme.{u}} (f : X ⟶ Y) : IsLocal (ordinaryMap f) := by
  intro x
  have := f.toHom.isLocal x
  constructor
  intro a ha
  let eX := UnpointedMonoidComparison.isoMulEquiv (X.stalkRecoveryIso x)
  let eY := UnpointedMonoidComparison.isoMulEquiv (Y.stalkRecoveryIso (f.toHom.toHom.hom.base x))
  have he := congrArg (fun k => k (WithZero.coeMonoidHom a)) (stalkRecoveryIso_naturality f x)
  change eX (WithZero.coeMonoidHom ((ordinaryMap f).hom.stalkMap x a)) =
    f.toHom.toHom.hom.stalkMap x (eY (WithZero.coeMonoidHom a)) at he
  have hu := (ha.map WithZero.coeMonoidHom).map eX
  erw [he] at hu
  have hv := hu.of_map (ConcreteCategory.hom (f.toHom.toHom.hom.stalkMap x)) _
  have hw := hv.map eY.symm
  rw [eY.symm_apply_apply] at hw
  exact (UnpointedMonoidComparison.isUnit_coe a).mp hw

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Recovery preserves actual open immersions. -/
instance ordinaryMap_openImmersion {X Y : ZeroAdjoinedScheme.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f.toHom.toHom] : SheafedSpace.IsOpenImmersion (ordinaryMap f) := by
  have H (x : X) : IsIso ((ordinaryMap f).hom.stalkMap x) := by
    have : IsIso (UnpointedMonoidComparison.adjoinZero.map ((ordinaryMap f).hom.stalkMap x)) := by
      apply (isIso_comp_right_iff _ (X.stalkRecoveryIso x).hom).mp
      rw [stalkRecoveryIso_naturality]
      have : IsIso (f.toHom.toHom.hom.stalkMap x) :=
        PresheafedSpace.IsOpenImmersion.stalk_iso f.toHom.toHom.hom x
      infer_instance
    exact isIso_of_reflects_iso ((ordinaryMap f).hom.stalkMap x) UnpointedMonoidComparison.adjoinZero
  exact SheafedSpace.IsOpenImmersion.of_stalk_iso (ordinaryMap f)
    (inferInstance : SheafedSpace.IsOpenImmersion f.toHom.toHom).base_open (H := H)

/-- Any native open immersion reflects zero on stalks. -/
theorem reflectsZero_of_openImmersion {X Y : PointedMonoidScheme.Space.{u}} (f : X ⟶ Y)
    [SheafedSpace.IsOpenImmersion f] (x : X) :
    UnpointedMonoidComparison.ReflectsZero (f.hom.stalkMap x) := by
  intro a ha
  exact (ConcreteCategory.bijective_of_isIso (f.hom.stalkMap x)).injective
    (ha.trans (map_zero _).symm)

/-- Native isomorphisms between restricted objects are restricted isomorphisms. -/
def isoOfSpaceIso {X Y : ZeroAdjoinedScheme.{u}}
    (e : X.toScheme.toSheafedSpace ≅ Y.toScheme.toSheafedSpace) : X ≅ Y where
  hom := ⟨⟨e.hom, PointedMonoidScheme.isLocal_of_openImmersion _⟩, reflectsZero_of_openImmersion _⟩
  inv := ⟨⟨e.inv, PointedMonoidScheme.isLocal_of_openImmersion _⟩, reflectsZero_of_openImmersion _⟩
  hom_inv_id := Hom.ext (PointedMonoidScheme.Scheme.Hom.ext e.hom_inv_id)
  inv_hom_id := Hom.ext (PointedMonoidScheme.Scheme.Hom.ext e.inv_hom_id)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- An ordinary affine with its newly adjoined zero, as a restricted pointed object. -/
def affine (M : CommMonCat.{u}) : ZeroAdjoinedScheme where
  toScheme := PointedMonoidScheme.Scheme.affine (PointedCommMonCat.of (WithZero M))
  locallyZeroAdjoined x := ⟨M, 𝟙 _, inferInstance, x, rfl⟩

end ZeroAdjoinedScheme

/-- An ordinary native sheafed-space isomorphism is a scheme isomorphism. -/
def Scheme.isoOfSpaceIso {X Y : Scheme.{u}}
    (e : X.toSheafedSpace ≅ Y.toSheafedSpace) : X ≅ Y where
  hom := ⟨e.hom, isLocal_of_openImmersion _⟩
  inv := ⟨e.inv, isLocal_of_openImmersion _⟩
  hom_inv_id := Hom.ext e.hom_inv_id
  inv_hom_id := Hom.ext e.inv_hom_id

/-- Zero adjoining lands in the precise restricted category, with actual
stalkwise zero-reflecting maps. -/
def Scheme.restrictedAdjoinZero : Scheme.{u} ⥤ ZeroAdjoinedScheme.{u} where
  obj X := ⟨Scheme.adjoinZero.obj X, locallyZeroAdjoined_zeroObj X.locallyAffine⟩
  map f := ⟨Scheme.adjoinZero.map f, zeroMap_reflectsZero f.toHom⟩
  map_id X := ZeroAdjoinedScheme.Hom.ext (Scheme.adjoinZero.map_id X)
  map_comp f g := ZeroAdjoinedScheme.Hom.ext (Scheme.adjoinZero.map_comp f g)


namespace Scheme

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Ordinary sections enter the sheafified zero-adjoined sheaf as sections whose
every germ is nonzero. -/
def recoveryUnitSection (X : Scheme.{u}) (U : Opens X) :
    X.toSheafedSpace.presheaf.obj (op U) →* (restrictedAdjoinZero.obj X).sections U where
  toFun s := ⟨(UnpointedMonoidSheafification.unit X.toSheafedSpace.carrier X.toSheafedSpace.sheaf).app
    (op U) (WithZero.coeMonoidHom s), by
      intro x hx hz
      have he := congrArg (fun k => k (WithZero.coeMonoidHom s))
        (UnpointedMonoidSheafification.stalkIso_germ X.toSheafedSpace.carrier
          X.toSheafedSpace.sheaf U x hx)
      change (UnpointedMonoidSheafification.stalkIso X.toSheafedSpace.carrier X.toSheafedSpace.sheaf x).hom
        ((zeroObj X.toSheafedSpace).presheaf.germ U x hx
          ((UnpointedMonoidSheafification.unit X.toSheafedSpace.carrier X.toSheafedSpace.sheaf).app
            (op U) (WithZero.coeMonoidHom s))) =
        WithZero.coeMonoidHom (X.toSheafedSpace.presheaf.germ U x hx s) at he
      change (zeroObj X.toSheafedSpace).presheaf.germ U x hx
        ((UnpointedMonoidSheafification.unit X.toSheafedSpace.carrier X.toSheafedSpace.sheaf).app
          (op U) (WithZero.coeMonoidHom s)) = 0 at hz
      erw [hz, map_zero] at he
      exact WithZero.coe_ne_zero he.symm⟩
  map_one' := by apply Subtype.ext; simp only [map_one]; rfl
  map_mul' a b := by apply Subtype.ext; simp only [map_mul]; rfl

/-- The ordinary recovery unit is an actual morphism of native sheaves. -/
def recoveryUnit (X : Scheme.{u}) : X.toSheafedSpace.sheaf ⟶ (restrictedAdjoinZero.obj X).sheaf where
  hom := {
    app U := CommMonCat.ofHom (X.recoveryUnitSection U.unop)
    naturality U V i := by
      apply CommMonCat.hom_ext
      apply MonoidHom.ext
      intro s
      apply Subtype.ext
      exact ConcreteCategory.congr_hom
        ((UnpointedMonoidSheafification.unit X.toSheafedSpace.carrier X.toSheafedSpace.sheaf).naturality i)
        (WithZero.coeMonoidHom s) }

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem recoveryUnit_stalk_equation (X : Scheme.{u}) (x : X)
    (a : X.toSheafedSpace.presheaf.stalk x) :
    (stalkIso X.toSheafedSpace x).hom
      (((restrictedAdjoinZero.obj X).stalkRecoveryIso x).hom
        (WithZero.coeMonoidHom ((TopCat.Presheaf.stalkFunctor (X := X.toSheafedSpace.carrier) CommMonCat x).map X.recoveryUnit.hom a))) =
      WithZero.coeMonoidHom a := by
  obtain ⟨U, hxU, s, rfl⟩ := X.toSheafedSpace.presheaf.exists_germ_eq a
  erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  erw [ZeroAdjoinedScheme.stalkRecoveryIso_germ (restrictedAdjoinZero.obj X) U ⟨x, hxU⟩
    (X.recoveryUnitSection U s)]
  have he := congrArg (fun k => k (WithZero.coeMonoidHom s))
    (UnpointedMonoidSheafification.stalkIso_germ X.toSheafedSpace.carrier X.toSheafedSpace.sheaf U x hxU)
  exact he

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The ordinary unit is invertible on native stalks. -/
instance recoveryUnit_stalk_isIso (X : Scheme.{u}) (x : X) :
    IsIso ((TopCat.Presheaf.stalkFunctor (X := X.toSheafedSpace.carrier) CommMonCat x).map X.recoveryUnit.hom) := by
  let e := UnpointedMonoidComparison.isoMulEquiv
    ((restrictedAdjoinZero.obj X).stalkRecoveryIso x ≪≫ stalkIso X.toSheafedSpace x)
  let d := UnpointedMonoidComparison.removeZeroEquiv e
  have he (a : X.toSheafedSpace.presheaf.stalk x) :
      (TopCat.Presheaf.stalkFunctor (X := X.toSheafedSpace.carrier) CommMonCat x).map X.recoveryUnit.hom a = d.symm a := by
    apply d.injective
    rw [d.apply_symm_apply]
    apply WithZero.coe_injective
    rw [UnpointedMonoidComparison.coe_removeZeroEquiv]
    exact X.recoveryUnit_stalk_equation x a
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (fun a => (TopCat.Presheaf.stalkFunctor (X := X.toSheafedSpace.carrier) CommMonCat x).map X.recoveryUnit.hom a)
  simp_rw [he]
  exact d.symm.bijective

instance recoveryUnit_isIso (X : Scheme.{u}) : IsIso X.recoveryUnit :=
  TopCat.Presheaf.isIso_of_stalkFunctor_map_iso X.recoveryUnit

/-- Ordinary sheaves are recovered from the germwise nonzero sections of their
sheafified zero adjoining. -/
def recoveryUnitIso (X : Scheme.{u}) : X.toSheafedSpace.sheaf ≅ (restrictedAdjoinZero.obj X).sheaf :=
  asIso X.recoveryUnit

/-- The ordinary recovery isomorphism retains the original topological space. -/
def recoveryUnitSpaceIso (X : Scheme.{u}) :
    X.toSheafedSpace ≅ (restrictedAdjoinZero.obj X).ordinarySpace :=
  SheafedSpace.fullyFaithfulForgetToPresheafedSpace.preimageIso
    (PresheafedSpace.isoOfComponents (Iso.refl X.toSheafedSpace.carrier)
      ((TopCat.Sheaf.forget CommMonCat X.toSheafedSpace.carrier).mapIso X.recoveryUnitIso))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
@[simp] theorem recoveryUnitSpaceIso_inv_c_app (X : Scheme.{u}) (U : (Opens X)ᵒᵖ) :
    X.recoveryUnitSpaceIso.inv.hom.c.app U = X.recoveryUnit.hom.app U := by
  change (TopCat.Presheaf.toPushforwardOfIso (Iso.refl X.toSheafedSpace.carrier) X.recoveryUnit.hom).app U = _
  rw [TopCat.Presheaf.toPushforwardOfIso_app]
  change X.toSheafedSpace.presheaf.map (𝟙 U) ≫ X.recoveryUnit.hom.app U = _
  erw [X.toSheafedSpace.presheaf.map_id U, Category.id_comp]

end Scheme

namespace ZeroAdjoinedScheme

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Recovering an actual zero-adjoined affine gives the independent ordinary affine. -/
def affineSpaceIso (M : CommMonCat.{u}) :
    (affine M).ordinarySpace ≅ UnpointedMonoidSheaf.sheafedSpace M :=
  ordinaryFunctor.mapIso (isoOfSpaceIso (X := affine M)
    (Y := Scheme.restrictedAdjoinZero.obj (Scheme.affine M)) (UnpointedMonoidSheaf.affineSpaceIso M)) ≪≫
      (Scheme.recoveryUnitSpaceIso (Scheme.affine M)).symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The recovered ordinary sheafed space is locally affine by recovering the
supplied affine open immersions. -/
theorem locallyAffine (X : ZeroAdjoinedScheme.{u}) : LocallyAffine X.ordinarySpace := by
  intro x
  obtain ⟨M, f, hf, p, hp⟩ := X.locallyZeroAdjoined x
  let := hf
  let g : affine M ⟶ X := ⟨⟨f, PointedMonoidScheme.isLocal_of_openImmersion f⟩,
    reflectsZero_of_openImmersion f⟩
  let e := affineSpaceIso M
  have : SheafedSpace.IsOpenImmersion g.toHom.toHom := hf
  have : SheafedSpace.IsOpenImmersion (ordinaryMap g) := inferInstance
  refine ⟨M, e.inv ≫ ordinaryMap g, inferInstance, e.hom.hom.base p, ?_⟩
  have he := congrArg (fun k => k.hom.base p) e.hom_inv_id
  change e.inv.hom.base (e.hom.hom.base p) = p at he
  change f.hom.base (e.inv.hom.base (e.hom.hom.base p)) = x
  rw [he]
  exact hp

/-- Recovery lands in independent ordinary schemes and local scheme maps. -/
def recover : ZeroAdjoinedScheme.{u} ⥤ Scheme.{u} where
  obj X := ⟨X.ordinarySpace, X.locallyAffine⟩
  map f := ⟨ordinaryMap f, ordinaryMap_isLocal f⟩
  map_id X := Scheme.Hom.ext (ordinaryMap_id X)
  map_comp f g := Scheme.Hom.ext (ordinaryMap_comp f g)

end ZeroAdjoinedScheme

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Ordinary recovery is naturally isomorphic to the identity. -/
def ordinaryRecoveryIso : Scheme.restrictedAdjoinZero ⋙ ZeroAdjoinedScheme.recover ≅ 𝟭 Scheme.{u} :=
  NatIso.ofComponents (fun X => (Scheme.isoOfSpaceIso (Scheme.recoveryUnitSpaceIso X)).symm) (by
    intro X Y f
    apply Scheme.Hom.ext
    apply SheafedSpace.ext
      (ZeroAdjoinedScheme.ordinaryMap (Scheme.restrictedAdjoinZero.map f) ≫ Y.recoveryUnitSpaceIso.inv)
      (X.recoveryUnitSpaceIso.inv ≫ f.toHom) rfl
    erw [eqToHom_refl, whiskerRight_id, Category.comp_id]
    apply NatTrans.ext
    funext U
    apply CommMonCat.hom_ext
    apply MonoidHom.ext
    intro s
    apply Subtype.ext
    change ((ZeroAdjoinedScheme.ordinaryMap (Scheme.restrictedAdjoinZero.map f)).hom.c.app U
      (Y.recoveryUnitSpaceIso.inv.hom.c.app U s)).val =
      (X.recoveryUnitSpaceIso.inv.hom.c.app ((Opens.map f.toHom.hom.base).op.obj U)
        (f.toHom.hom.c.app U s)).val
    rw [Scheme.recoveryUnitSpaceIso_inv_c_app, Scheme.recoveryUnitSpaceIso_inv_c_app]
    exact congrArg (fun k => k (WithZero.coeMonoidHom s)) (zeroMap_fac_app f.toHom U))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem recoverySpaceIso_inv_naturality {X Y : ZeroAdjoinedScheme.{u}} (f : X ⟶ Y) :
    f.toHom.toHom ≫ Y.recoverySpaceIso.inv =
      X.recoverySpaceIso.inv ≫ zeroMap (ZeroAdjoinedScheme.ordinaryMap f) := by
  apply SheafedSpace.ext (f.toHom.toHom ≫ Y.recoverySpaceIso.inv)
    (X.recoverySpaceIso.inv ≫ zeroMap (ZeroAdjoinedScheme.ordinaryMap f)) rfl
  erw [eqToHom_refl, whiskerRight_id, Category.comp_id]
  change Y.recoverySpaceIso.inv.hom.c ≫ f.toHom.toHom.hom.c =
    (zeroMap (ZeroAdjoinedScheme.ordinaryMap f)).hom.c ≫
      whiskerLeft (Opens.map f.toHom.toHom.hom.base).op X.recoverySpaceIso.inv.hom.c
  rw [X.recoverySpaceIso_inv_c, Y.recoverySpaceIso_inv_c]
  apply sheafification_hom_ext Y.toScheme.toSheafedSpace.carrier Y.sheaf
    ((TopCat.Sheaf.pushforward PointedCommMonCat f.toHom.toHom.hom.base).obj X.toScheme.toSheafedSpace.sheaf)
  apply NatTrans.ext
  funext U
  change (UnpointedMonoidSheafification.unit _ Y.sheaf).app U ≫
    (Y.recovery.hom.app U ≫ f.toHom.toHom.hom.c.app U) =
    (UnpointedMonoidSheafification.unit _ Y.sheaf).app U ≫
      ((zeroMap (ZeroAdjoinedScheme.ordinaryMap f)).hom.c.app U ≫
        X.recovery.hom.app ((Opens.map f.toHom.toHom.hom.base).op.obj U))
  erw [← Category.assoc, Y.recovery_fac_app U, ← Category.assoc,
    zeroMap_fac_app (X := X.ordinarySpace) (Y := Y.ordinarySpace) (ZeroAdjoinedScheme.ordinaryMap f) U]
  erw [Category.assoc, X.recovery_fac_app ((Opens.map f.toHom.toHom.hom.base).op.obj U)]
  apply MonoidWithZeroHom.ext
  intro a
  induction a using WithZero.recZeroCoe with
  | zero =>
    change f.toHom.toHom.hom.c.app U 0 = 0
    exact map_zero _
  | coe a => rfl

/-- Pointed recovery is naturally isomorphic to the identity. -/
def pointedRecoveryInverseIso : 𝟭 ZeroAdjoinedScheme.{u} ≅
    ZeroAdjoinedScheme.recover ⋙ Scheme.restrictedAdjoinZero :=
  NatIso.ofComponents (fun X => (ZeroAdjoinedScheme.isoOfSpaceIso
    (X := (ZeroAdjoinedScheme.recover ⋙ Scheme.restrictedAdjoinZero).obj X) (Y := X)
    X.recoverySpaceIso).symm) (by
      intro X Y f
      exact ZeroAdjoinedScheme.Hom.ext (PointedMonoidScheme.Scheme.Hom.ext
        (recoverySpaceIso_inv_naturality f)))

/-- Ordinary monoid schemes are equivalent to locally zero-adjoined pointed
schemes with stalkwise zero-reflecting arrows. Both inverse comparisons were
derived from native sheafification, fractions, and actual chart maps. -/
def equivalence : Scheme.{u} ≌ ZeroAdjoinedScheme.{u} :=
  CategoryTheory.Equivalence.mk Scheme.restrictedAdjoinZero ZeroAdjoinedScheme.recover
    ordinaryRecoveryIso.symm pointedRecoveryInverseIso.symm

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Open immersions are also reflected by sheafified zero adjoining. -/
theorem zeroMap_openImmersion_iff {X Y : Space.{u}} (f : X ⟶ Y) :
    SheafedSpace.IsOpenImmersion (zeroMap f) ↔ SheafedSpace.IsOpenImmersion f := by
  constructor
  · intro hf
    let := hf
    have H (x : X) : IsIso (f.hom.stalkMap x) := by
      have : IsIso (UnpointedMonoidComparison.adjoinZero.map (f.hom.stalkMap x)) := by
        apply (isIso_comp_left_iff (stalkIso Y (f.hom.base x)).hom _).mp
        rw [← stalkMap_naturality]
        have : IsIso ((zeroMap f).hom.stalkMap x) :=
          PresheafedSpace.IsOpenImmersion.stalk_iso (zeroMap f).hom x
        infer_instance
      exact isIso_of_reflects_iso (f.hom.stalkMap x) UnpointedMonoidComparison.adjoinZero
    exact SheafedSpace.IsOpenImmersion.of_stalk_iso f hf.base_open (H := H)
  · intro hf
    let := hf
    infer_instance

/-- Joint surjectivity of actual chart maps is preserved and reflected. -/
theorem zeroMap_cover_iff {ι : Type*} {X : Space.{u}} (U : ι → Space.{u}) (f : ∀ i, U i ⟶ X) :
    (∀ x : zeroObj X, ∃ i, x ∈ Set.range (zeroMap (f i)).hom.base) ↔
      ∀ x : X, ∃ i, x ∈ Set.range (f i).hom.base := Iff.rfl

/-- The ordinary and zero-adjoined small Zariski sites have the same open objects,
arrows, and native covering sieves; the structure sheaves are compared above. -/
theorem zeroObj_coveringSieve_iff (X : Space.{u}) (U : Opens X)
    (S : Sieve U) :
    S ∈ Opens.grothendieckTopology (zeroObj X).carrier U ↔
      S ∈ Opens.grothendieckTopology X.carrier U := Iff.rfl

/-- Recovery preserves and reflects joint surjectivity of actual charts. -/
theorem recover_cover_iff {ι : Type*} {X : ZeroAdjoinedScheme.{u}}
    (U : ι → ZeroAdjoinedScheme.{u}) (f : ∀ i, U i ⟶ X) :
    (∀ x : (ZeroAdjoinedScheme.recover.obj X), ∃ i,
      x ∈ Set.range (ZeroAdjoinedScheme.recover.map (f i)).toHom.hom.base) ↔
      ∀ x : X, ∃ i, x ∈ Set.range (f i).toHom.toHom.hom.base := Iff.rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The intrinsic arrow restriction agrees with zero reflection on affine coefficients. -/
theorem affineMap_reflectsZero_iff (M N : CommMonCat.{u}) (f : WithZero M →*₀ WithZero N) :
    (∀ q, UnpointedMonoidComparison.ReflectsZero ((PointedMonoidSheaf.affineMap f).hom.stalkMap q)) ↔
      UnpointedMonoidComparison.ReflectsZero f := by
  rw [← UnpointedMonoidComparison.primeMap_reflectsZero_iff]
  constructor
  · intro h q a ha
    let e := PointedMonoidSheaf.stalkEquiv (WithZero M) (PointedMonoidSpectrum.comap f q)
    have hw : (PointedMonoidSheaf.affineMap f).hom.stalkMap q (e.symm a) = 0 := by
      apply (PointedMonoidSheaf.stalkEquiv (WithZero N) q).injective
      rw [map_zero, PointedMonoidSheaf.affineMap_stalk]
      change PointedMonoidSpectrum.primeMap f q (e (e.symm a)) = 0
      rw [e.apply_symm_apply]
      exact ha
    have hz := h q (e.symm a) hw
    have he := congrArg e hz
    simpa only [e.apply_symm_apply, map_zero] using he
  · intro h q a ha
    have he := PointedMonoidSheaf.affineMap_stalk f q a
    rw [ha, map_zero] at he
    have hz := h q _ he.symm
    apply (PointedMonoidSheaf.stalkEquiv (WithZero M) (PointedMonoidSpectrum.comap f q)).injective
    rw [map_zero]
    exact hz

namespace ZeroAdjoinedScheme

/-- A principal localization of a zero-adjoined affine is again zero-adjoined. -/
def principalAffineIso (M : CommMonCat.{u}) (a : M) :
    PointedMonoidSheaf.sheafedSpace (WithZero (Localization (Submonoid.powers a))) ≅
      PointedMonoidSheaf.sheafedSpace (Localization (Submonoid.powers (WithZero.coeMonoidHom a))) :=
  PointedMonoidScheme.Scheme.forget.mapIso (PointedMonoidScheme.Scheme.spec.mapIso
    (PointedCommMonCat.isoOfMulEquiv (X := PointedCommMonCat.of
      (Localization (Submonoid.powers (WithZero.coeMonoidHom a))))
      (Y := PointedCommMonCat.of (WithZero (Localization (Submonoid.powers a))))
      (UnpointedMonoidComparison.principalLocalizationEquiv a)).op)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Zero-adjoined affine charts refine every open neighborhood by actual principal
localization maps. -/
theorem exists_affineChart_le (X : ZeroAdjoinedScheme.{u}) (U : Opens X) (x : U) :
    ∃ (M : CommMonCat.{u}) (k : PointedMonoidSheaf.sheafedSpace (WithZero M) ⟶ X.toScheme.toSheafedSpace),
      SheafedSpace.IsOpenImmersion k ∧ x.val ∈ Set.range k.hom.base ∧ Set.range k.hom.base ⊆ U := by
  obtain ⟨M, g, hg, p, hp⟩ := X.locallyZeroAdjoined x.val
  let := hg
  have hpU : p ∈ (Opens.map g.hom.base).obj U := by
    change g.hom.base p ∈ U
    rw [hp]
    exact x.property
  obtain ⟨V, ⟨a, rfl⟩, ha, hsub⟩ :=
    PointedMonoidSpectrum.basicOpen_basis.exists_subset_of_mem_open hpU
      ((Opens.map g.hom.base).obj U).isOpen
  induction a using WithZero.recZeroCoe with
  | zero => exact (ha p.zero_mem').elim
  | coe a =>
    let e := principalAffineIso M a
    let l := PointedMonoidSheaf.affineMap
      (PointedMonoidLocalization.of (Submonoid.powers (WithZero.coeMonoidHom a)))
    let k := e.hom ≫ l ≫ g
    have hk : Set.range k.hom.base ⊆ U := by
      rintro y ⟨q, rfl⟩
      apply hsub
      change l.hom.base (e.hom.hom.base q) ∈ PointedMonoidSpectrum.basicOpen (WithZero.coeMonoidHom a)
      erw [← PointedMonoidScheme.principal_range (WithZero.coeMonoidHom a)]
      exact ⟨e.hom.hom.base q, rfl⟩
    let q := (PointedMonoidSpectrum.principalHomeomorph (WithZero.coeMonoidHom a)).symm ⟨p, ha⟩
    have hq : l.hom.base q = p := congrArg Subtype.val
      ((PointedMonoidSpectrum.principalHomeomorph (WithZero.coeMonoidHom a)).apply_symm_apply ⟨p, ha⟩)
    have he : e.hom.hom.base (e.inv.hom.base q) = q := congrArg (fun z => z.hom.base q) e.inv_hom_id
    refine ⟨CommMonCat.of (Localization (Submonoid.powers a)), k, inferInstance,
      ⟨e.inv.hom.base q, ?_⟩, hk⟩
    change g.hom.base (l.hom.base (e.hom.hom.base (e.inv.hom.base q))) = x.val
    rw [he, hq]
    exact hp

/-- A genuine affine refinement of a scheme map at a point. All maps are
supplied geometric maps and the coefficient map is recovered from affine Hom. -/
structure AffineRefinement {X Y : ZeroAdjoinedScheme.{u}}
    (f : X.toScheme ⟶ Y.toScheme) (x : X) where
  sourceMonoid : CommMonCat.{u}
  targetMonoid : CommMonCat.{u}
  sourceChart : PointedMonoidSheaf.sheafedSpace (WithZero sourceMonoid) ⟶ X.toScheme.toSheafedSpace
  targetChart : PointedMonoidSheaf.sheafedSpace (WithZero targetMonoid) ⟶ Y.toScheme.toSheafedSpace
  sourceOpen : SheafedSpace.IsOpenImmersion sourceChart
  targetOpen : SheafedSpace.IsOpenImmersion targetChart
  mem_source : x ∈ Set.range sourceChart.hom.base
  coefficient : WithZero targetMonoid →*₀ WithZero sourceMonoid
  fac : sourceChart ≫ f.toHom = PointedMonoidSheaf.affineMap coefficient ≫ targetChart

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Actual affine refinements exist for every local scheme map, before imposing
any zero-reflection condition. -/
theorem nonempty_affineRefinement {X Y : ZeroAdjoinedScheme.{u}}
    (f : X.toScheme ⟶ Y.toScheme) (x : X) : Nonempty (AffineRefinement f x) := by
  obtain ⟨N, l, hl, q, hq⟩ := Y.locallyZeroAdjoined (f.toHom.hom.base x)
  let := hl
  let U : Opens X := ⟨f.toHom.hom.base ⁻¹' Set.range l.hom.base,
    hl.base_open.isOpen_range.preimage f.toHom.hom.base.hom.continuous⟩
  have hxU : x ∈ U := ⟨q, hq⟩
  obtain ⟨M, k, hk, hx, hsub⟩ := X.exists_affineChart_le U ⟨x, hxU⟩
  let := hk
  have hr : Set.range (k ≫ f.toHom).hom.base ⊆ Set.range l.hom.base := by
    rintro y ⟨p, rfl⟩
    exact hsub ⟨p, rfl⟩
  let g := PointedMonoidScheme.liftOpen l (k ≫ f.toHom) hr
  have hg : PointedMonoidScheme.IsLocal g := by
    apply PointedMonoidScheme.isLocal_of_comp_open g l
    rw [PointedMonoidScheme.liftOpen_fac]
    exact PointedMonoidScheme.isLocal_comp (PointedMonoidScheme.isLocal_of_openImmersion k) f.isLocal
  refine ⟨⟨M, N, k, l, hk, hl, hx, PointedMonoidSheaf.globalMap g, ?_⟩⟩
  rw [PointedMonoidSheaf.affineMap_globalMap g hg]
  exact (PointedMonoidScheme.liftOpen_fac l (k ≫ f.toHom) hr).symm

/-- Zero reflection on actual stalk maps is closed under composition. -/
theorem stalkReflectsZero_comp {X Y Z : PointedMonoidScheme.Space.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∀ x, UnpointedMonoidComparison.ReflectsZero (f.hom.stalkMap x))
    (hg : ∀ y, UnpointedMonoidComparison.ReflectsZero (g.hom.stalkMap y)) :
    ∀ x, UnpointedMonoidComparison.ReflectsZero ((f ≫ g).hom.stalkMap x) := by
  intro x a ha
  have he := congrArg (fun k => k a) (PresheafedSpace.stalkMap.comp f.hom g.hom x)
  exact hg (f.hom.base x) a (hf x _ (he ▸ ha))

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A target open chart can be cancelled from the zero-reflection condition. -/
theorem stalkReflectsZero_of_comp_open {X Y Z : PointedMonoidScheme.Space.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) [SheafedSpace.IsOpenImmersion g]
    (h : ∀ x, UnpointedMonoidComparison.ReflectsZero ((f ≫ g).hom.stalkMap x)) :
    ∀ x, UnpointedMonoidComparison.ReflectsZero (f.hom.stalkMap x) := by
  intro x a ha
  let e := UnpointedMonoidComparison.isoMulEquiv (asIso (g.hom.stalkMap (f.hom.base x)))
  have he := congrArg (fun k => k (e.symm a)) (PresheafedSpace.stalkMap.comp f.hom g.hom x)
  have hz : (f ≫ g).hom.stalkMap x (e.symm a) = 0 := by
    erw [he]
    change f.hom.stalkMap x (e (e.symm a)) = 0
    rw [e.apply_symm_apply]
    exact ha
  have hb := h x (e.symm a) hz
  have hc := congrArg e hb
  simpa only [e.apply_symm_apply, map_zero] using hc

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The intrinsic morphism restriction is equivalent to zero-reflecting
coefficient maps on actual affine refinements around every point. -/
theorem stalkReflectsZero_iff_affineRefinements {X Y : ZeroAdjoinedScheme.{u}}
    (f : X.toScheme ⟶ Y.toScheme) :
    (∀ x, UnpointedMonoidComparison.ReflectsZero (f.toHom.hom.stalkMap x)) ↔
      ∀ x : X, ∃ R : AffineRefinement f x, UnpointedMonoidComparison.ReflectsZero R.coefficient := by
  constructor
  · intro h x
    let R := Classical.choice (nonempty_affineRefinement f x)
    let := R.sourceOpen
    let := R.targetOpen
    refine ⟨R, (affineMap_reflectsZero_iff R.targetMonoid R.sourceMonoid R.coefficient).mp ?_⟩
    apply stalkReflectsZero_of_comp_open (PointedMonoidSheaf.affineMap R.coefficient) R.targetChart
    rw [← R.fac]
    exact stalkReflectsZero_comp R.sourceChart f.toHom (reflectsZero_of_openImmersion R.sourceChart) h
  · intro h x a ha
    obtain ⟨R, hR⟩ := h x
    let := R.targetOpen
    have hc := stalkReflectsZero_comp (PointedMonoidSheaf.affineMap R.coefficient) R.targetChart
      ((affineMap_reflectsZero_iff R.targetMonoid R.sourceMonoid R.coefficient).mpr hR)
      (reflectsZero_of_openImmersion R.targetChart)
    rw [← R.fac] at hc
    have hd : ∀ z ∈ Set.range R.sourceChart.hom.base,
        UnpointedMonoidComparison.ReflectsZero (f.toHom.hom.stalkMap z) := by
      rintro z ⟨p, rfl⟩ b hb
      apply hc p b
      have he := congrArg (fun k => k b) (PresheafedSpace.stalkMap.comp R.sourceChart.hom f.toHom.hom p)
      erw [he]
      change R.sourceChart.hom.stalkMap p (f.toHom.hom.stalkMap (R.sourceChart.hom.base p) b) = 0
      rw [hb, map_zero]
    exact hd x R.mem_source a ha

end ZeroAdjoinedScheme

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse comparison preserves and reflects actual open immersions. -/
theorem recover_openImmersion_iff {X Y : ZeroAdjoinedScheme.{u}} (f : X ⟶ Y) :
    SheafedSpace.IsOpenImmersion (ZeroAdjoinedScheme.ordinaryMap f) ↔
      SheafedSpace.IsOpenImmersion f.toHom.toHom := by
  constructor
  · intro hf
    let := hf
    have H (x : X) : IsIso (f.toHom.toHom.hom.stalkMap x) := by
      apply (isIso_comp_left_iff (Y.stalkRecoveryIso (f.toHom.toHom.hom.base x)).hom _).mp
      rw [← ZeroAdjoinedScheme.stalkRecoveryIso_naturality]
      have : IsIso ((ZeroAdjoinedScheme.ordinaryMap f).hom.stalkMap x) :=
        PresheafedSpace.IsOpenImmersion.stalk_iso (ZeroAdjoinedScheme.ordinaryMap f).hom x
      infer_instance
    exact SheafedSpace.IsOpenImmersion.of_stalk_iso f.toHom.toHom hf.base_open (H := H)
  · intro hf
    let := hf
    infer_instance

end UnpointedMonoidScheme
