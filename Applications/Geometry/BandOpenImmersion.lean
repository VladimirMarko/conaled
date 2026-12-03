import Applications.Geometry.BandScheme

/-! # Null-reflecting open immersions

Open immersions require actual band isomorphisms on the image opens. The
underlying monoid open immersion alone does not supply null reflection.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Topology AlgebraicGeometry
open PointedMonoidAlgebra PointedMonoidSpectrum PointedMonoidSheaf
open Applications.Matroid.Coefficients
universe u
namespace BandSpace

/-- Enriched open immersions are native band sheaf open immersions. -/
abbrev IsOpenImmersion {X Y : Space.{u}} (f : X ⟶ Y) : Prop :=
  SheafedSpace.IsOpenImmersion (toBand.map f)

/-- Forgetting a band open immersion preserves its section isomorphisms. -/
instance underlying_open {X Y : PointedMonoidScheme.Space.{u}}
    {E : Enrichment X} {D : Enrichment Y} (f : Map E D)
    [h : SheafedSpace.IsOpenImmersion f.toBand] : SheafedSpace.IsOpenImmersion f.hom where
  base_open := h.base_open
  c_iso U := by
    have := h.c_iso U
    exact inferInstanceAs (IsIso (BandCat.toPointed.map
      (f.toBand.hom.c.app (op (h.base_open.functor.obj U)))))

/-- A particular band map with invertible monoid map is invertible when it
also reflects nullity. This is not a global forgetful-reflection instance. -/
theorem isIso_of_null_reflecting {A B : BandCat.{u}} (f : A ⟶ B)
    [IsIso (BandCat.toPointed.map f)]
    (reflects : ∀ s : Multiset A, IsNull (s.map (fun x => f x)) → IsNull s) : IsIso f := by
  let m := asIso (BandCat.toPointed.map f)
  let e : A ≃* B := {
    toFun := m.hom
    invFun := m.inv
    left_inv := fun x => congrArg (fun g => g x) m.hom_inv_id
    right_inv := fun x => congrArg (fun g => g x) m.inv_hom_id
    map_mul' := m.hom.map_mul }
  let b := BandCat.isoOfMulEquiv e (fun _ h => f.map_null h) (fun s h => by
    apply reflects (s.map e.symm)
    change IsNull ((s.map e.symm).map e)
    simpa only [Multiset.map_map, Function.comp_def, MulEquiv.apply_symm_apply,
      Multiset.map_id'] using h)
  have he : b.hom = f := Applications.Matroid.Coefficients.Hom.ext fun _ => rfl
  rw [← he]
  infer_instance

/-- Restriction of an enriched space along any open embedding. -/
def restrict (X : Space.{u}) {U : TopCat.{u}} {f : U ⟶ X.toMonoid.carrier}
    (h : IsOpenEmbedding f) : Space.{u} :=
  Space.ofBand (X.enrichment.sheafedSpace.restrict h)

/-- The restriction inclusion preserves nullity and is local on native stalks. -/
def ofRestrict (X : Space.{u}) {U : TopCat.{u}} {f : U ⟶ X.toMonoid.carrier}
    (h : IsOpenEmbedding f) : restrict X h ⟶ X := by
  let m : Map (restrict X h).enrichment X.enrichment :=
    Map.ofBand (X.enrichment.sheafedSpace.ofRestrict h)
  have : SheafedSpace.IsOpenImmersion m.toBand :=
    SheafedSpace.IsOpenImmersion.ofRestrict X.enrichment.sheafedSpace h
  exact { m with isLocal := PointedMonoidScheme.isLocal_of_openImmersion m.hom }

instance ofRestrict_open (X : Space.{u}) {U : TopCat.{u}} {f : U ⟶ X.toMonoid.carrier}
    (h : IsOpenEmbedding f) : IsOpenImmersion (ofRestrict X h) :=
  SheafedSpace.IsOpenImmersion.ofRestrict X.enrichment.sheafedSpace h

/-- Factor an enriched map through an enriched open immersion by the native
band sheaf lift. Null preservation is supplied by its actual inverse sections. -/
def Map.liftOpen {X Y Z : PointedMonoidScheme.Space.{u}}
    {E : Enrichment X} {D : Enrichment Y} {K : Enrichment Z}
    (f : Map E K) [SheafedSpace.IsOpenImmersion f.toBand] (g : Map D K)
    (h : Set.range g.hom.hom.base ⊆ Set.range f.hom.hom.base) : Map D E :=
  Map.ofBand (InducedCategory.homMk
    (PresheafedSpace.IsOpenImmersion.lift f.toBand.hom g.toBand.hom h))

@[simp] theorem Map.liftOpen_fac {X Y Z : PointedMonoidScheme.Space.{u}}
    {E : Enrichment X} {D : Enrichment Y} {K : Enrichment Z}
    (f : Map E K) [SheafedSpace.IsOpenImmersion f.toBand] (g : Map D K)
    (h : Set.range g.hom.hom.base ⊆ Set.range f.hom.hom.base) :
    Map.comp (f.liftOpen g h) f = g := by
  apply Map.bandEquiv.injective
  exact InducedCategory.hom_ext
    (PresheafedSpace.IsOpenImmersion.lift_fac f.toBand.hom g.toBand.hom h)

/-- Null preservation cancels through a null-reflecting open immersion. -/
theorem Map.null_preserving_of_comp_open {X Y Z : PointedMonoidScheme.Space.{u}}
    {E : Enrichment X} {D : Enrichment Y} {K : Enrichment Z}
    (f : X ⟶ Y) (g : Map D K) [SheafedSpace.IsOpenImmersion g.toBand]
    (h : Map E K) (he : h.hom = f ≫ g.hom) :
    ∃ m : Map E D, m.hom = f := by
  have hr : Set.range h.hom.hom.base ⊆ Set.range g.hom.hom.base := by
    rw [he]
    rintro _ ⟨x,rfl⟩
    exact ⟨f.hom.base x,rfl⟩
  refine ⟨g.liftOpen h hr,?_⟩
  apply (cancel_mono g.hom).mp
  have hf := congrArg Map.hom (Map.liftOpen_fac g h hr)
  exact hf.trans he

/-- The enriched lift of a local map is local on its native stalks. -/
def liftOpen {X Y Z : Space.{u}} (f : X ⟶ Z) [hf : IsOpenImmersion f] (g : Y ⟶ Z)
    (h : Set.range g.hom.hom.base ⊆ Set.range f.hom.hom.base) : Y ⟶ X := by
  let : SheafedSpace.IsOpenImmersion f.toMap.toBand := hf
  let : SheafedSpace.IsOpenImmersion f.hom := underlying_open f.toMap
  refine { toMap := f.toMap.liftOpen g.toMap h, isLocal := ?_ }
  apply PointedMonoidScheme.isLocal_of_comp_open _ f.hom
  have he := congrArg Map.hom (Map.liftOpen_fac f.toMap g.toMap h)
  change (f.toMap.liftOpen g.toMap h).hom ≫ f.hom = g.hom at he
  rw [he]
  exact g.isLocal

@[simp] theorem liftOpen_fac {X Y Z : Space.{u}} (f : X ⟶ Z) [hf : IsOpenImmersion f]
    (g : Y ⟶ Z) (h : Set.range g.hom.hom.base ⊆ Set.range f.hom.hom.base) :
    liftOpen f g h ≫ f = g := by
  let : SheafedSpace.IsOpenImmersion f.toMap.toBand := hf
  exact Hom.ext (congrArg Map.hom (Map.liftOpen_fac f.toMap g.toMap h))

/-- An open immersion of native band sheaves is an intrinsic local map. -/
def ofNativeOpen {X Y : Space.{u}} (f : toBand.obj X ⟶ toBand.obj Y)
    [hf : SheafedSpace.IsOpenImmersion f] : X ⟶ Y := by
  let m := Map.ofBand f
  let : SheafedSpace.IsOpenImmersion m.toBand := hf
  exact { m with isLocal := PointedMonoidScheme.isLocal_of_openImmersion m.hom }

@[simp] theorem toBand_ofNativeOpen {X Y : Space.{u}}
    (f : toBand.obj X ⟶ toBand.obj Y) [SheafedSpace.IsOpenImmersion f] :
    toBand.map (ofNativeOpen f) = f := rfl

instance ofNativeOpen_open {X Y : Space.{u}} (f : toBand.obj X ⟶ toBand.obj Y)
    [SheafedSpace.IsOpenImmersion f] : IsOpenImmersion (ofNativeOpen f) := by
  change SheafedSpace.IsOpenImmersion f
  infer_instance

instance comp_open {X Y Z : Space.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [hf : IsOpenImmersion f] [hg : IsOpenImmersion g] : IsOpenImmersion (f ≫ g) := by
  change SheafedSpace.IsOpenImmersion (toBand.map f ≫ toBand.map g)
  infer_instance

instance liftOpen_open {X Y Z : Space.{u}} (f : X ⟶ Z) [hf : IsOpenImmersion f]
    (g : Y ⟶ Z) [hg : IsOpenImmersion g]
    (h : Set.range g.hom.hom.base ⊆ Set.range f.hom.hom.base) :
    IsOpenImmersion (liftOpen f g h) := by
  let : SheafedSpace.IsOpenImmersion f.toMap.toBand := hf
  let : SheafedSpace.IsOpenImmersion g.toMap.toBand := hg
  let := PresheafedSpace.IsOpenImmersion.pullback_snd_isIso_of_range_subset
    f.toMap.toBand.hom g.toMap.toBand.hom h
  change PresheafedSpace.IsOpenImmersion
    (inv (pullback.snd f.toMap.toBand.hom g.toMap.toBand.hom) ≫
      pullback.fst f.toMap.toBand.hom g.toMap.toBand.hom)
  infer_instance

instance open_mono {X Y : Space.{u}} (f : X ⟶ Y) [hf : IsOpenImmersion f] : Mono f := by
  apply toBand.mono_of_mono_map
  infer_instance

/-- An open square is a pullback when its source is exactly the inverse image
of the other open. The universal property ranges over all intrinsic spaces. -/
def openPullbackIsLimit {P X Y Z : Space.{u}}
    (c : P ⟶ X) [hc : IsOpenImmersion c] (d : P ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) [hg : IsOpenImmersion g]
    (h : c ≫ f = d ≫ g)
    (hr : Set.range c.hom.hom.base = f.hom.hom.base ⁻¹' Set.range g.hom.hom.base) :
    IsLimit (PullbackCone.mk c d h) := by
  apply PullbackCone.isLimitAux'
  intro s
  have hs : Set.range s.fst.hom.hom.base ⊆ Set.range c.hom.hom.base := by
    rw [hr]
    rintro _ ⟨x, rfl⟩
    refine ⟨s.snd.hom.hom.base x, ?_⟩
    exact (congrArg (fun k => k.hom.hom.base x) s.condition).symm
  refine ⟨liftOpen c s.fst hs, liftOpen_fac c s.fst hs, ?_, ?_⟩
  · change liftOpen c s.fst hs ≫ d = s.snd
    apply (cancel_mono g).mp
    rw [Category.assoc, ← h, ← Category.assoc, liftOpen_fac, s.condition]
  · intro n hn _
    apply (cancel_mono c).mp
    exact hn.trans (liftOpen_fac c s.fst hs).symm

/-- The same open square is a pullback among all band sheafed spaces, without
a locality assumption on test morphisms. -/
def nativeOpenPullbackIsLimit
    {P X Y Z : SheafedSpace.{u+1,u,u} BandCat.{u}}
    (c : P ⟶ X) [hc : SheafedSpace.IsOpenImmersion c] (d : P ⟶ Y)
    (f : X ⟶ Z) (g : Y ⟶ Z) [hg : SheafedSpace.IsOpenImmersion g]
    (h : c ≫ f = d ≫ g)
    (hr : Set.range c.hom.base = f.hom.base ⁻¹' Set.range g.hom.base) :
    IsLimit (PullbackCone.mk c d h) := by
  apply PullbackCone.isLimitAux'
  intro s
  have hs : Set.range s.fst.hom.base ⊆ Set.range c.hom.base := by
    rw [hr]
    rintro _ ⟨x, rfl⟩
    exact ⟨s.snd.hom.base x, (congrArg (fun k => k.hom.base x) s.condition).symm⟩
  let l : s.pt ⟶ P := InducedCategory.homMk
    (PresheafedSpace.IsOpenImmersion.lift c.hom s.fst.hom hs)
  have hl : l ≫ c = s.fst := InducedCategory.hom_ext
    (PresheafedSpace.IsOpenImmersion.lift_fac c.hom s.fst.hom hs)
  refine ⟨l, hl, ?_, ?_⟩
  · change l ≫ d = s.snd
    apply (cancel_mono g).mp
    rw [Category.assoc, ← h, ← Category.assoc, hl, s.condition]
  · intro n hn _
    apply (cancel_mono c).mp
    exact hn.trans hl.symm

/-- The image of an open lift is the inverse image of the original map's image. -/
theorem liftOpen_range {X Y Z : Space.{u}} (f : X ⟶ Z) [hf : IsOpenImmersion f]
    (g : Y ⟶ Z) (h : Set.range g.hom.hom.base ⊆ Set.range f.hom.hom.base) :
    Set.range (liftOpen f g h).hom.hom.base = f.hom.hom.base ⁻¹' Set.range g.hom.hom.base := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (congrArg (fun k => k.hom.hom.base y) (liftOpen_fac f g h)).symm⟩
  · rintro ⟨y, hy⟩
    refine ⟨y, hf.base_open.injective ?_⟩
    exact (congrArg (fun k => k.hom.hom.base y) (liftOpen_fac f g h)).trans hy

/-- Any enriched open with the intersection image represents the actual pullback. -/
def intersectionPullbackCone {P X Y Z : Space.{u}} (f : X ⟶ Z) [IsOpenImmersion f]
    (g : Y ⟶ Z) [IsOpenImmersion g] (h : P ⟶ Z)
    (hr : Set.range h.hom.hom.base = Set.range f.hom.hom.base ∩ Set.range g.hom.hom.base) :
    PullbackCone f g :=
  PullbackCone.mk (liftOpen f h (hr ▸ Set.inter_subset_left))
    (liftOpen g h (hr ▸ Set.inter_subset_right)) (by simp only [liftOpen_fac])

def intersectionPullbackIsLimit {P X Y Z : Space.{u}} (f : X ⟶ Z) [IsOpenImmersion f]
    (g : Y ⟶ Z) [IsOpenImmersion g] (h : P ⟶ Z) [IsOpenImmersion h]
    (hr : Set.range h.hom.hom.base = Set.range f.hom.hom.base ∩ Set.range g.hom.hom.base) :
    IsLimit (intersectionPullbackCone f g h hr) := by
  apply openPullbackIsLimit
  rw [liftOpen_range, hr]
  ext x
  exact and_iff_right ⟨x, rfl⟩

end BandSpace

namespace BandScheme
variable (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B]

/-- Iterated prime localization is a band isomorphism, including reflection. -/
def localizationPrimeIso (S : Submonoid B) (q : Prime (BandLocalization.Carrier S)) :
    BandCat.of (BandLocalization.Carrier (comap (BandLocalization.of S) q).complement) ≅
      BandCat.of (BandLocalization.Carrier q.complement) := by
  let p := comap (BandLocalization.of S) q
  let e : BandLocalization.Carrier p.complement ≃* BandLocalization.Carrier q.complement :=
    localizationPrimeEquiv S q
  let g : BandLocalization.Carrier S →*₀ BandLocalization.Carrier p.complement :=
    e.symm.toMonoidWithZeroHom.comp (BandLocalization.of q.complement)
  have hg (a : B) : g (BandLocalization.of S a) = BandLocalization.of p.complement a := by
    apply e.symm_apply_eq.mpr
    exact (primeMap_of (BandLocalization.of S) q a).symm
  let gb : Hom (BandLocalization.Carrier S) (BandLocalization.Carrier p.complement) := {
    __ := g
    map_null h := BandLocalization.lift_preserves_null S g (BandLocalization.unit p.complement) hg h }
  exact BandCat.isoOfMulEquiv e
    (fun _ h => (primeMapHom (BandLocalization.unit S) q).map_null h)
    (fun _ h => BandLocalization.lift_preserves_null q.complement e.symm.toMonoidWithZeroHom
      gb (fun _ => rfl) h)

/-- Principal localization is an enriched open immersion: its actual section
comparisons reflect nullity through the iterated-localization band isomorphism. -/
instance principal_isOpenImmersion (a : B) :
    BandSpace.IsOpenImmersion (specMap (BandLocalization.unit (Submonoid.powers a))) := by
  let f := specMap (BandLocalization.unit (Submonoid.powers a))
  let m := f.hom
  let hm : SheafedSpace.IsOpenImmersion m := PointedMonoidScheme.principal_isOpenImmersion a
  refine { base_open := hm.base_open, c_iso := ?_ }
  intro V
  let U := hm.base_open.functor.obj V
  let : IsIso (BandCat.toPointed.map ((BandSpace.toBand.map f).hom.c.app (op U))) := hm.c_iso V
  change IsIso ((BandSpace.toBand.map f).hom.c.app (op U))
  apply BandSpace.isIso_of_null_reflecting
  intro s hs p
  rcases p with ⟨p,hp⟩
  rcases hp with ⟨q,hq,rfl⟩
  have hn := hs ⟨q,⟨q,hq,rfl⟩⟩
  apply (BandCat.null_iff_iso (localizationPrimeIso B (Submonoid.powers a) q)
    (s.map (fun z => (z.val ⟨comap (BandLocalization.of (Submonoid.powers a)) q,
      ⟨q,hq,rfl⟩⟩ : BandLocalization.Carrier
        (comap (BandLocalization.of (Submonoid.powers a)) q).complement)))).mpr
  erw [Multiset.map_map] at hn ⊢
  exact hn

/-- A principal localization map, retaining its exact band structure. -/
def principalMap (a : B) : affine (BandLocalization.Carrier (Submonoid.powers a)) ⟶ affine B :=
  specMap (BandLocalization.unit _)

instance principalMap_open (a : B) : BandSpace.IsOpenImmersion (principalMap B a) :=
  principal_isOpenImmersion B a

/-- Products of denominators give the actual intersection of the principal images. -/
theorem principal_pair_range (a b : B) :
    Set.range (principalMap B (a*b)).hom.hom.base =
      Set.range (principalMap B a).hom.hom.base ∩ Set.range (principalMap B b).hom.hom.base := by
  change Set.range (affineMap (PointedMonoidLocalization.of (Submonoid.powers (a*b)))).hom.base =
    Set.range (affineMap (PointedMonoidLocalization.of (Submonoid.powers a))).hom.base ∩
      Set.range (affineMap (PointedMonoidLocalization.of (Submonoid.powers b))).hom.base
  rw [PointedMonoidScheme.principal_range, PointedMonoidScheme.principal_range,
    PointedMonoidScheme.principal_range, basicOpen_mul]

/-- Principal pair intersection, valid also when either denominator is nilpotent or zero. -/
def principalPairCone (a b : B) : CategoryTheory.Limits.PullbackCone (principalMap B a) (principalMap B b) :=
  BandSpace.intersectionPullbackCone _ _ (principalMap B (a*b)) (principal_pair_range B a b)

def principalPairIsLimit (a b : B) : CategoryTheory.Limits.IsLimit (principalPairCone B a b) :=
  BandSpace.intersectionPullbackIsLimit _ _ _ (principal_pair_range B a b)

/-- Triple intersections retain all three denominators, with their geometric
universal property obtained by the same principal pair construction twice. -/
theorem principal_triple_range (a b c : B) :
    Set.range (principalMap B ((a*b)*c)).hom.hom.base =
      (Set.range (principalMap B a).hom.hom.base ∩ Set.range (principalMap B b).hom.hom.base) ∩
        Set.range (principalMap B c).hom.hom.base := by
  rw [principal_pair_range, principal_pair_range]

end BandScheme
