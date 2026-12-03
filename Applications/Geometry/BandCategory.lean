import Applications.Geometry.PointedMonoidCategory
import Applications.Matroid.BandPresentation

/-! # Bands and null-local limits

Forgetting nullity is faithful but does not reflect isomorphisms. A limit of
underlying pointed monoids lifts when its cone jointly detects finite nullity.
-/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits PointedMonoidAlgebra
open Applications.Matroid.Coefficients
universe u v w

/-- Bands, including the trivial band. -/
structure BandCat where
  of ::
  carrier : Type u
  [monoid : CommMonoidWithZero carrier]
  [nullRelation : NullRelation carrier]
  [band : Band carrier]

attribute [instance] BandCat.monoid BandCat.nullRelation BandCat.band
instance : CoeSort BandCat.{u} (Type u) := ⟨BandCat.carrier⟩

namespace BandCat
instance : LargeCategory BandCat.{u} where
  Hom X Y := Hom X Y
  id X := Hom.id X
  comp f g := g.comp f
  id_comp f := Hom.comp_id f
  comp_id f := Hom.id_comp f
  assoc f g h := (Hom.comp_assoc h g f).symm

instance {X Y : BandCat.{u}} : CoeFun (X ⟶ Y) (fun _ => X → Y) :=
  ⟨fun f => (show Hom X Y from f).toMonoidWithZeroHom⟩

/-- Forget only the null relation. This functor is not conservative. -/
def toPointed : BandCat.{u} ⥤ PointedCommMonCat.{u} where
  obj X := .of X
  map f := f.toMonoidWithZeroHom

instance : toPointed.Faithful where
  map_injective h := Hom.ext fun x => congrArg (fun f => f x) h

/-- A multiplicative equivalence is a band isomorphism precisely with both
null-preservation directions; bijectivity alone does not supply them. -/
def isoOfMulEquiv {X Y : BandCat.{u}} (e : X ≃* Y)
    (forward : ∀ s : Multiset X, IsNull s → IsNull (s.map e))
    (backward : ∀ s : Multiset Y, IsNull s → IsNull (s.map e.symm)) : X ≅ Y where
  hom := { e.toMonoidWithZeroHom with map_null := forward _ }
  inv := { e.symm.toMonoidWithZeroHom with map_null := backward _ }
  hom_inv_id := Hom.ext e.symm_apply_apply
  inv_hom_id := Hom.ext e.apply_symm_apply

/-- Lift a monoid limit when finite nullity is detected by the cone legs. -/
def isLimitOfNullLocal {J : Type v} [Category.{w} J] {F : J ⥤ BandCat.{u}}
    (c : Cone F) (hc : IsLimit (toPointed.mapCone c))
    (locality : ∀ s : Multiset c.pt,
      (∀ j, IsNull (s.map (fun x => (c.π.app j) x))) → IsNull s) : IsLimit c where
  lift d := {
    __ := hc.lift (toPointed.mapCone d)
    map_null := by
      intro s hs
      apply locality
      intro j
      have hd := (d.π.app j).map_null hs
      have he := hc.fac (toPointed.mapCone d) j
      change (c.π.app j).toMonoidWithZeroHom.comp (hc.lift (toPointed.mapCone d)) =
        (d.π.app j).toMonoidWithZeroHom at he
      erw [Multiset.map_map]
      convert hd using 1
      apply congrArg (fun f => s.map f)
      funext x
      exact congrArg (fun f => f x) he }
  fac d j := by
    apply toPointed.map_injective
    exact hc.fac (toPointed.mapCone d) j
  uniq d m hm := by
    apply toPointed.map_injective
    apply hc.uniq (toPointed.mapCone d)
    intro j
    exact congrArg (fun f => toPointed.map f) (hm j)

namespace Limits
variable {J : Type u} [Category.{v} J] (F : J ⥤ BandCat.{u})

/-- Compatible families in the underlying monoid diagram. -/
def Carrier := ((F ⋙ toPointed) ⋙ forget PointedCommMonCat).sections
instance : CommMonoidWithZero (Carrier F) :=
  inferInstanceAs (CommMonoidWithZero ((F ⋙ toPointed) ⋙ forget PointedCommMonCat).sections)
instance : NullRelation (Carrier F) :=
  ⟨fun s => ∀ j, @IsNull (F.obj j) inferInstance (s.map (fun x => x.val j))⟩

/-- Coordinatewise negatives remain compatible because band maps preserve them. -/
def negative (x : Carrier F) : Carrier F :=
  ⟨fun j => Band.negative (F := F.obj j) (x.val j), fun {i j} f => by
    change (F.map f) (Band.negative (F := F.obj i) (x.val i)) = Band.negative (F := F.obj j) (x.val j)
    exact (Hom.map_bandNegative (F.map f) (x.val i)).trans
      (congrArg (Band.negative (F := F.obj j)) (x.property f))⟩

instance : Band (Carrier F) where
  empty j := null_empty
  zero_cons s := by
    constructor
    · intro h j
      have hj := h j
      erw [Multiset.map_cons] at hj
      exact (null_zero_cons (F := F.obj j) _).mp hj
    · intro h j
      erw [Multiset.map_cons]
      exact (null_zero_cons (F := F.obj j) _).mpr (h j)
  add hs ht j := by
    erw [Multiset.map_add]
    exact Band.add (hs j) (ht j)
  scale a {s} hs j := by
    have h := Band.scale (F := F.obj j) (a.val j) (hs j)
    erw [Multiset.map_map] at h ⊢
    exact h
  unique_partner x := by
    refine ⟨negative F x, fun j => Band.null_pair (F := F.obj j) (x.val j), ?_⟩
    intro y hy
    apply Subtype.ext
    funext j
    exact Band.eq_negative (F := F.obj j) (hy j)

/-- The band cone has nullity detected coordinatewise. -/
def cone : Cone F where
  pt := .of (Carrier F)
  π := {
    app j := {
      toFun := fun x => x.val j
      map_zero' := rfl
      map_one' := rfl
      map_mul' _ _ := rfl
      map_null h := h j }
    naturality _i _j f := Hom.ext fun x => (x.property f).symm }

/-- Compatible families give the categorical limit of bands. -/
def isLimit : IsLimit (cone F) :=
  isLimitOfNullLocal (cone F) (PointedCommMonCat.limitConeIsLimit (F ⋙ toPointed))
    (fun _ h => h)

end Limits

instance {J : Type u} [Category.{v} J] (F : J ⥤ BandCat.{u}) : HasLimit F :=
  ⟨⟨Limits.cone F, Limits.isLimit F⟩⟩
instance {J : Type u} [Category.{v} J] : HasLimitsOfShape J BandCat.{u} where
  has_limit _ := inferInstance
instance : HasLimitsOfSize.{v,u} BandCat.{u} where
  has_limits_of_shape _ _ := inferInstance

noncomputable instance {J : Type u} [Category.{v} J] :
    PreservesLimitsOfShape J toPointed.{u} where
  preservesLimit {F} := preservesLimit_of_preserves_limit_cone (Limits.isLimit F)
    (PointedCommMonCat.limitConeIsLimit (F ⋙ toPointed))
noncomputable instance : PreservesLimitsOfSize.{v,u} toPointed.{u} where
  preservesLimitsOfShape := inferInstance

/-- Nullity in any band limit is detected jointly by its legs. -/
theorem null_iff_legs {J : Type u} [Category.{v} J] {F : J ⥤ BandCat.{u}}
    (c : Cone F) (hc : IsLimit c) (s : Multiset c.pt) :
    IsNull s ↔ ∀ j, IsNull (s.map (fun x => (c.π.app j) x)) := by
  constructor
  · intro h j
    exact (c.π.app j).map_null h
  · intro h
    let f := (Limits.isLimit F).lift c
    let g := hc.lift (Limits.cone F)
    have hf : IsNull (s.map (fun x => f x)) := by
      intro j
      have he := (Limits.isLimit F).fac c j
      change f ≫ (Limits.cone F).π.app j = c.π.app j at he
      erw [Multiset.map_map]
      convert h j using 1
      apply congrArg (fun k => s.map k)
      funext x
      exact congrArg (fun k => k x) he
    have hg := g.map_null hf
    have he : f ≫ g = 𝟙 c.pt := by
      apply hc.hom_ext
      intro j
      rw [Category.assoc, hc.fac, (Limits.isLimit F).fac, Category.id_comp]
    change IsNull ((s.map (fun x => f x)).map (fun x => g x)) at hg
    rw [Multiset.map_map] at hg
    have he' : (fun x => g (f x)) = id := funext fun x => congrArg (fun k => k x) he
    simpa only [Function.comp_def, he', Multiset.map_id] using hg

/-- A band isomorphism preserves and reflects every finite null relation. -/
theorem null_iff_iso {A B : BandCat.{u}} (e : A ≅ B) (s : Multiset A) :
    IsNull s ↔ IsNull (s.map (fun a => e.hom a)) := by
  constructor
  · exact e.hom.map_null
  · intro h
    have hi := e.inv.map_null h
    rw [Multiset.map_map] at hi
    have he : (fun a => e.inv (e.hom a)) = id :=
      funext fun a => congrArg (fun f => f a) e.hom_inv_id
    change IsNull (s.map (fun a => e.inv (e.hom a))) at hi
    rwa [he, Multiset.map_id] at hi

end BandCat
