import Applications.Geometry.BandCategory
import Applications.Geometry.BandSheaf
import Applications.Geometry.PointedMonoidScheme

/-! # Local null enrichment of native monoid sheaves

Null relations are section data. Their locality lifts the native monoid sheaf
condition to the category of bands without assuming that forgetting nullity
reflects isomorphisms.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open PointedMonoidAlgebra Applications.Matroid.Coefficients
universe u

namespace BandSpace
/-- A native monoid sheaf with sectionwise band structure and local nullity. -/
structure Enrichment (X : PointedMonoidScheme.Space.{u}) where
  nullRelation (U : Opens X) : NullRelation (X.presheaf.obj (op U))
  band (U : Opens X) : @Band (X.presheaf.obj (op U)) inferInstance (nullRelation U)
  restriction {U V : Opens X} (i : U ⟶ V) (s : Multiset (X.presheaf.obj (op V))) :
    @IsNull _ (nullRelation V) s →
      @IsNull _ (nullRelation U) (s.map (X.presheaf.map i.op))
  locality {ι : Type u} (U : ι → Opens X)
    (s : Multiset (X.presheaf.obj (op (iSup U)))) :
    (∀ i, @IsNull _ (nullRelation (U i))
      (s.map (X.presheaf.map (homOfLE (le_iSup U i)).op))) →
      @IsNull _ (nullRelation (iSup U)) s


/-- Bundle each enriched section object without changing its carrier. -/
def Enrichment.obj {X : PointedMonoidScheme.Space.{u}} (E : Enrichment X)
    (U : Opens X) : BandCat :=
  @BandCat.of (X.presheaf.obj (op U)) inferInstance (E.nullRelation U) (E.band U)

/-- The band presheaf retains precisely the native section carriers and maps. -/
def Enrichment.presheaf {X : PointedMonoidScheme.Space.{u}} (E : Enrichment X) :
    TopCat.Presheaf BandCat X where
  obj U := E.obj U.unop
  map i := { X.presheaf.map i with map_null := E.restriction i.unop _ }
  map_id U := Hom.ext fun x => congrArg (fun f => f x) (X.presheaf.map_id U)
  map_comp i j := Hom.ext fun x => congrArg (fun f => f x) (X.presheaf.map_comp i j)

/-- Forgetting the enrichment recovers the given presheaf definitionally. -/
theorem Enrichment.forget_presheaf {X : PointedMonoidScheme.Space.{u}} (E : Enrichment X) :
    E.presheaf ⋙ BandCat.toPointed = X.presheaf := rfl

/-- Null locality lifts the actual native gluing limit to bands. -/
theorem Enrichment.isSheaf {X : PointedMonoidScheme.Space.{u}} (E : Enrichment X) :
    E.presheaf.IsSheaf := by
  apply E.presheaf.isSheaf_iff_isSheafPairwiseIntersections.mpr
  intro ι U
  have hc := (X.IsSheaf.isSheafPairwiseIntersections U).some
  refine ⟨BandCat.isLimitOfNullLocal _ hc ?_⟩
  intro s hs
  apply E.locality U s
  intro i
  exact hs (op (Pairwise.single i))

/-- A genuine band-valued sheaf, derived from the local enrichment laws. -/
def Enrichment.sheaf {X : PointedMonoidScheme.Space.{u}} (E : Enrichment X) :
    TopCat.Sheaf BandCat X := ⟨E.presheaf,E.isSheaf⟩

/-- The affine pointwise construction supplies the generic enrichment interface. -/
def affineEnrichment (B : Type u) [CommMonoidWithZero B] [NullRelation B] [Band B] :
    Enrichment (PointedMonoidSheaf.sheafedSpace B) where
  nullRelation U := BandSheaf.sectionsNullRelation U
  band U := BandSheaf.sectionsBand U
  restriction i s h := BandSheaf.pointwiseNull_restrict i s h
  locality U s h := by
    apply BandSheaf.null_of_cover U (fun i => homOfLE (le_iSup U i)) _ s h
    intro p
    exact (Opens.mem_iSup.mp p.property)

/-- Forgetting a band sheaf preserves its gluing limits, without reflection. -/
def forgetSpace {X : TopCat.{u}} (F : TopCat.Sheaf BandCat.{u} X) :
    PointedMonoidScheme.Space.{u} where
  carrier := X
  presheaf := F.1 ⋙ BandCat.toPointed
  IsSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections _).mpr
    intro ι U
    exact ⟨isLimitOfPreserves BandCat.toPointed
      ((TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections F.1).mp F.2 U).some⟩

/-- A band-valued sheaf supplies local null enrichment of its native monoid sheaf. -/
def ofSheaf {X : TopCat.{u}} (F : TopCat.Sheaf BandCat.{u} X) :
    Enrichment (forgetSpace F) where
  nullRelation U := (F.1.obj (op U)).nullRelation
  band U := (F.1.obj (op U)).band
  restriction i _ h := (F.1.map i.op).map_null h
  locality U s h := by
    apply (BandCat.null_iff_legs _ ((TopCat.Presheaf.isSheaf_iff_isSheafPairwiseIntersections F.1).mp F.2 U).some s).mpr
    intro j
    rcases j with ⟨j⟩
    cases j with
    | single i => exact h i
    | pair i j =>
      have hn := (F.1.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op).map_null (h i)
      erw [Multiset.map_map] at hn
      convert hn using 1 <;> try rfl
      apply congrArg (fun k => s.map k)
      funext x
      exact congrArg (fun k => k x)
        (F.1.map_comp (homOfLE (le_iSup U i)).op
          (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op)

/-- Reconstructing the band presheaf after forgetting and enriching loses no data. -/
theorem ofSheaf_presheaf {X : TopCat.{u}} (F : TopCat.Sheaf BandCat.{u} X) :
    (ofSheaf F).presheaf = F.1 := rfl

/-- The converse construction recovers the original enrichment, including nullity. -/
theorem ofSheaf_sheaf {X : PointedMonoidScheme.Space.{u}} (E : Enrichment X) :
    ofSheaf E.sheaf = E := rfl

/-- A monoid sheaf transformation with precisely its component null preservation. -/
structure SheafHom {X : PointedMonoidScheme.Space.{u}} (E D : Enrichment X) where
  hom : X.presheaf ⟶ X.presheaf
  map_null (U : Opens X) (s : Multiset (X.presheaf.obj (op U))) :
    @IsNull _ (E.nullRelation U) s →
      @IsNull _ (D.nullRelation U) (s.map (hom.app (op U)))

/-- The comparison identifies maps as well as section objects. -/
def sheafHomEquiv {X : PointedMonoidScheme.Space.{u}} (E D : Enrichment X) :
    SheafHom E D ≃ (E.presheaf ⟶ D.presheaf) where
  toFun f := {
    app U := { f.hom.app U with map_null := f.map_null U.unop _ }
    naturality _i _j k := Hom.ext fun x => congrArg (fun h => h x) (f.hom.naturality k) }
  invFun f := {
    hom := {
      app U := (f.app U).toMonoidWithZeroHom
      naturality _i _j k := congrArg (fun h => h.toMonoidWithZeroHom) (f.naturality k) }
    map_null U _ h := (f.app (op U)).map_null h }
  left_inv _f := rfl
  right_inv _f := rfl

end BandSpace
