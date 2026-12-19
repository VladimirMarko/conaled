import Applications.Orbifolds.CircleChange
import Mathlib.CategoryTheory.WithTerminal.Basic
import Mathlib.CategoryTheory.SingleObj

/-! Circle quotients on a regular orbit cover. The parameter can vary
independently of the cover. A section over the terminal orbit is an
object on the cover with compatible transition arrows for its deck group. -/
noncomputable section
namespace Orbifolds.CircleDescent
open CategoryTheory Limits VerticalAction CircleChange SourceLifts TangentStages
open CategoricalPullback FormalCircle

variable (X : Type) [Category X] (R : Type) [CommRing R]

abbrev PairData := CatCommSqOver (project R).toFunctor (project R).toFunctor X
abbrev VerticalData := CatCommSqOver (project (DualNumber R)).toFunctor (zero R).toFunctor X

/-- In either diagram, glue the two legs and retain the comparison
isomorphism as a natural isomorphism on the overlap groupoid. -/
def pairSections : (X ⥤ Point (pairs R)) ≌ PairData X R :=
  ((pair_square R).comparison (lifts R)).congrRight.trans (functorEquiv _ _ X)

def verticalSections : (X ⥤ Point (pairs R)) ≌ VerticalData X R :=
  ((vertical_square R).comparison (lifts _)).congrRight.trans (functorEquiv _ _ X)

def mixed : PairData X R ≌ VerticalData X R :=
  (pairSections X R).symm.trans (verticalSections X R)

def witnessSections : (X ⥤ NormalTarget R) ≌ VerticalData X R :=
  (normal R).congrRight.trans (functorEquiv _ _ X)

def addSections : PairData X R ⥤ (X ⥤ Point (lifted R)) :=
  (functorEquiv _ _ X).inverse ⋙ (Functor.whiskeringRight _ _ _).obj (VerticalAction.sum R)

def mixedOnPairs : (pairSections X R).functor ⋙ (mixed X R).functor ≅
    (verticalSections X R).functor :=
  Functor.isoWhiskerRight (pairSections X R).unitIso.symm (verticalSections X R).functor

variable {X R} {A B : Alg}

def mixedChange (f : A ⟶ B) (P : X ⥤ PairTarget A.Carrier) :
    P ⋙ reindex (scalar f) ⋙ (vertical _).functor ≅
      P ⋙ (vertical _).functor ⋙ normalized f :=
  Functor.isoWhiskerLeft P (natural f)

def addChange (f : A ⟶ B) (P : X ⥤ PairTarget A.Carrier) :
    P ⋙ reindex (scalar f) ⋙ VerticalAction.sum B.Carrier ≅
      P ⋙ VerticalAction.sum _ ⋙ (changeOne (scalar f)).toFunctor :=
  Functor.isoWhiskerLeft P (reindexSum _)

theorem detect {F G : PairData X R ⥤ VerticalData X R} (α β : F ⟶ G)
    (h : ∀ P, α.app ((pairSections X R).functor.obj P) =
      β.app ((pairSections X R).functor.obj P)) : α = β :=
  (pairSections X R).symm.congrLeft.functor.map_injective (NatTrans.ext (funext h))


def compareWitness (P : PairData X R) :
    (witnessSections X R).functor.obj
      ((functorEquiv _ _ X).inverse.obj P ⋙ (vertical R).functor) ≅ (mixed X R).functor.obj P :=
  (functorEquiv _ _ X).functor.mapIso (Functor.isoWhiskerLeft
    ((pairSections X R).inverse.obj P ⋙ (vertical_square R).compare) (normal R).counitIso)

def addOnPairs (P : X ⥤ Point (pairs R)) :
    (addSections X R).obj ((pairSections X R).functor.obj P) ≅ P ⋙ (add R).toFunctor :=
  Functor.isoWhiskerRight ((functorEquiv _ _ X).unitIso.app (P ⋙ (pair_square R).compare)).symm
    (VerticalAction.sum R) ≪≫ Functor.isoWhiskerLeft P (sumOnPairs R)

section Three
open OrbitAtlas
variable (R)

private def firstTwo : Map (family R (Fin 3)) (pairs R) :=
  ⟨⟨⟨fun g => (g.1,g.2 0,g.2 1),rfl⟩,fun _ _ => rfl⟩,
    fun z => (z.1,z.2 0,z.2 1),fun _ _ => rfl⟩

private def lastTwo : Map (family R (Fin 3)) (pairs R) :=
  ⟨⟨⟨fun g => (g.1,g.2 1,g.2 2),rfl⟩,fun _ _ => rfl⟩,
    fun z => (z.1,z.2 1,z.2 2),fun _ _ => rfl⟩

def leftStep : Map (family R (Fin 3)) (pairs R) where
  labels := ⟨⟨fun g => (g.1,g.2 0*g.2 1,g.2 2),Prod.ext rfl (Prod.ext (one_mul _) rfl)⟩,
    fun _ _ => Prod.ext rfl (Prod.ext (mul_mul_mul_comm _ _ _ _) rfl)⟩
  points z := (z.1,z.2 0+z.2 1,z.2 2)
  target g z := Prod.ext rfl (Prod.ext
    (congrArg Prod.snd ((add R).target ((firstTwo R).labels g) ((firstTwo R).points z))) rfl)

def rightStep : Map (family R (Fin 3)) (pairs R) where
  labels := ⟨⟨fun g => (g.1,g.2 0,g.2 1*g.2 2),Prod.ext rfl (Prod.ext rfl (one_mul _))⟩,
    fun _ _ => Prod.ext rfl (Prod.ext rfl (mul_mul_mul_comm _ _ _ _))⟩
  points z := (z.1,z.2 0,z.2 1+z.2 2)
  target g z := Prod.ext rfl (Prod.ext rfl
    (by
      have e := congrArg Prod.snd ((add R).target ((lastTwo R).labels g) ((lastTwo R).points z))
      exact e))

private theorem assoc_obj (z : SourceLifts.Point (family R (Fin 3))) :
    ((leftStep R).toFunctor ⋙ (add R).toFunctor).obj z =
    ((rightStep R).toFunctor ⋙ (add R).toFunctor).obj z :=
  SourceLifts.Point.ext (Prod.ext rfl (add_assoc _ _ _))

def assocIso : (leftStep R).toFunctor ⋙ (add R).toFunctor ≅
    (rightStep R).toFunctor ⋙ (add R).toFunctor :=
  NatIso.ofComponents (fun x => eqToIso (assoc_obj R x)) (by
    intro x y h
    have tr {a b : SourceLifts.Point (lifted R)} (e : a = b) :
        (eqToHom e).label = 1 := by subst b; rfl
    apply SourceLifts.Arrow.ext
    change (eqToHom (assoc_obj R y)).label * (add R).labels ((leftStep R).labels h.label) =
      (add R).labels ((rightStep R).labels h.label) * (eqToHom (assoc_obj R x)).label
    rw [tr,tr,one_mul,mul_one]
    exact Prod.ext rfl (mul_assoc _ _ _))

def paste (P : X ⥤ SourceLifts.Point (family R (Fin 3))) :
    (addSections X R).obj ((pairSections X R).functor.obj (P ⋙ (leftStep R).toFunctor)) ≅
    (addSections X R).obj ((pairSections X R).functor.obj (P ⋙ (rightStep R).toFunctor)) :=
  addOnPairs (P ⋙ (leftStep R).toFunctor) ≪≫ Functor.isoWhiskerLeft P (assocIso R) ≪≫
    (addOnPairs (P ⋙ (rightStep R).toFunctor)).symm

end Three

section Orbit
variable (H : Type) [Group H]

abbrev Site := WithTerminal (SingleObj H)
abbrev atlas : Site H := .of (SingleObj.star _)
abbrev terminal : Site H := .star
def cover : atlas H ⟶ terminal H := PUnit.unit

/-- The regular orbit is a common refinement for every covering sieve
on the terminal orbit. Every deck transformation lies over its identity. -/
theorem covering (S : Sieve (terminal H)) :
    S ∈ GrothendieckTopology.dense (terminal H) ↔ S (cover H) := by
  constructor
  · intro h
    obtain ⟨Z,k,hk⟩ := h (cover H)
    cases Z with
    | star => exact PEmpty.elim k
    | of z => exact hk
  · intro h Y f
    cases Y with
    | star => exact ⟨_,cover H,h⟩
    | of z => exact ⟨_,𝟙 _,h⟩

theorem atlas_covering (S : Sieve (atlas H)) (h : S ∈ GrothendieckTopology.dense (atlas H)) :
    S = ⊤ := by
  obtain ⟨Z,k,hk⟩ := h (𝟙 _)
  rw [Category.comp_id] at hk
  cases Z with
  | star => exact PEmpty.elim k
  | of z =>
    apply Sieve.id_mem_iff_eq_top.mp
    let g : H := k
    have e : (show atlas H ⟶ .of z from (g⁻¹ : H)) ≫ k = 𝟙 (atlas H) := mul_inv_cancel g
    rw [← e]
    exact S.downward_closed hk _

theorem deck (g : H) : (show atlas H ⟶ atlas H from g) ≫ cover H = cover H := rfl

variable {H}
variable {Y : Type} [Category Y]

/-- For a groupoid Y these are the normalized descent data on the only
proper covering sieve. Its arrows are the deck transformations. -/
abbrev Sections (H : Type) [Group H] (Y : Type) [Category Y] := SingleObj H ⥤ Y

def representatives (H : Type) [Group H] (Y : Type) [Category Y] :
    (Functor.const (SingleObj H) : Y ⥤ Sections H Y).FullyFaithful where
  preimage α := α.app (SingleObj.star _)
  map_preimage _ := rfl
  preimage_map _ := rfl

theorem local_detection {F G : Sections H Y} (α β : F ⟶ G)
    (h : α.app (SingleObj.star _) = β.app (SingleObj.star _)) : α = β :=
  NatTrans.ext (funext fun _ => h)

variable (H)

def regular : Sieve (terminal H) where
  arrows Y _ := Y = atlas H
  downward_closed := by
    intro Y Z f h g
    change Y = atlas H at h
    subst Y
    cases Z with
    | star => exact PEmpty.elim g
    | of z => rfl

theorem proper : regular H ≠ ⊤ := by
  intro e
  have h := Sieve.id_mem_iff_eq_top.mpr e
  change terminal H = atlas H at h
  cases h

theorem common (S : Sieve (terminal H)) :
    S ∈ GrothendieckTopology.dense (terminal H) ↔ regular H ≤ S := by
  rw [covering]
  constructor
  · intro h Y g hg
    change Y = atlas H at hg
    subst Y
    exact h
  · exact fun h => h _ rfl

/-- Every arrow to the terminal orbit is unique given its domain. The
category of the regular sieve is therefore induced on those domains. -/
abbrev Domains := {Z : Site H // regular H (show Z ⟶ terminal H from by cases Z <;> exact PUnit.unit)}
abbrev Overlap := InducedCategory (Site H) (fun z : Domains H => z.val)

def index : SingleObj H ⥤ Overlap H where
  obj _ := (⟨atlas H,rfl⟩ : Domains H)
  map g := InducedCategory.homMk g
  map_id _ := rfl
  map_comp _ _ := rfl

def overlapEquiv : SingleObj H ≌ Overlap H := by
  let F : (index H).FullyFaithful := {
    preimage := fun f => f.hom
    map_preimage := fun _ => rfl
    preimage_map := fun _ => rfl }
  letI := F.full
  letI := F.faithful
  letI : (index H).EssSurj := by
    constructor
    rintro ⟨Z,h⟩
    change Z = atlas H at h
    subst Z
    exact ⟨SingleObj.star _,⟨Iso.refl _⟩⟩
  letI : (index H).IsEquivalence := {}
  exact (index H).asEquivalence

def descentData (Y : Type) [Category Y] : (Overlap H ⥤ Y) ≌ Sections H Y :=
  (overlapEquiv H).symm.congrLeft


/-- Lift the two comparison arrows on the very same atlas. No
trivialization of a section over the terminal orbit is needed. -/
theorem common_lifts (p : PairData (SingleObj H) R) (v : VerticalData (SingleObj H) R) :
    ∃ a b : Point (pairs R),
      Nonempty ((pair_square R).compare.obj a ≅
        ((functorEquiv _ _ _).inverse.obj p).obj (SingleObj.star H)) ∧
      Nonempty ((vertical_square R).compare.obj b ≅
        ((functorEquiv _ _ _).inverse.obj v).obj (SingleObj.star H)) := by
  obtain ⟨a,ha⟩ := ((pair_square R).covers (lifts R)).mem_essImage
    (((functorEquiv _ _ _).inverse.obj p).obj (SingleObj.star H))
  obtain ⟨b,hb⟩ := ((vertical_square R).covers (lifts _)).mem_essImage
    (((functorEquiv _ _ _).inverse.obj v).obj (SingleObj.star H))
  exact ⟨a,b,ha,hb⟩

end Orbit

open SquareKit SmoothAlgebra
attribute [local instance] DualExtension.smoothStructure

def exchanged (A : Alg) (x b d : A.Carrier) : DualNumber (DualNumber A.Carrier) :=
  ⟨⟨x,b⟩,⟨0,d⟩⟩

/-- Evaluate the image of a whole section on a chart after interchange.
The strict presentation is identified with the weak operation by mixedOnPairs. -/
theorem flip_point (A : Alg) (P : X ⥤ Point (pairs A.Carrier)) (x : X) :
    let v := ((verticalSections X A.Carrier).functor.obj P).fst.obj x
    let p := (P.obj x).val
    let z := (unpack _).symm v.val
    (ProbeTangent.flip z.1,ProbeTangent.flip z.2) =
      (exchanged A p.1.1 p.2.1.1 p.2.2.1,exchanged A p.1.2 p.2.1.2 p.2.2.2) := by
  dsimp only
  change (ProbeTangent.flip ((unpack _).symm ((mix A.Carrier).points (P.obj x).val)).1,
    ProbeTangent.flip ((unpack _).symm ((mix A.Carrier).points (P.obj x).val)).2) = _
  rw [mixed_point A]
  exact Prod.ext (interchange A _ _ _) (interchange A _ _ _)

theorem flip_arrow (A : Alg) (P : X ⥤ Point (pairs A.Carrier)) {x y : X} (h : x ⟶ y) :
    let g := (P.map h).label
    let j := (((verticalSections X A.Carrier).functor.obj P).fst.map h).label
    let r := spin j.1 j.2.toAdd
    (ProbeTangent.flip r.x,ProbeTangent.flip r.y) =
      (exchanged A g.1.x (-g.2.1.toAdd*g.1.y) (-g.2.2.toAdd*g.1.y),
       exchanged A g.1.y (g.2.1.toAdd*g.1.x) (g.2.2.toAdd*g.1.x)) := by
  have e := mixed_label A (P.map h).label
  exact Prod.ext ((congrArg ProbeTangent.flip (congrArg Prod.fst e)).trans (interchange A _ _ _))
    ((congrArg ProbeTangent.flip (congrArg Prod.snd e)).trans (interchange A _ _ _))

/-- The normalized comparison of a family at each chart agrees with the
composite using the intermediate chart, including the final counit. -/
theorem mixed_comp {C : Alg} (f : A ⟶ B) (g : B ⟶ C)
    (P : X ⥤ PairTarget A.Carrier) (x : X) :
    (mixedChange (f ≫ g) P).hom.app x =
      (mixedChange g (P ⋙ direct f)).hom.app x ≫
      (normalized g).map ((mixedChange f P).hom.app x) ≫
      (normComp f g).hom.app ((vertical A.Carrier).functor.obj (P.obj x)) :=
  NatTrans.congr_app (congrArg Iso.hom (natural_comp f g)) (P.obj x)

theorem mixed_id (A : Alg) (P : X ⥤ PairTarget A.Carrier) (x : X) :
    (mixedChange (𝟙 A) P).hom.app x ≫
      (normUnit A).hom.app ((vertical A.Carrier).functor.obj (P.obj x)) = 𝟙 _ :=
  NatTrans.congr_app (congrArg Iso.hom (natural_id A)) (P.obj x)

theorem addition_comp {C : Alg} (f : A ⟶ B) (g : B ⟶ C)
    (P : X ⥤ PairTarget A.Carrier) (x : X) :
    (addChange (f ≫ g) P).hom.app x =
      (addChange g (P ⋙ direct f)).hom.app x ≫
      (changeOne (scalar g)).toFunctor.map ((addChange f P).hom.app x) :=
  NatTrans.congr_app (congrArg Iso.hom (add_comp f g)) (P.obj x)

theorem addition_id (A : Alg) (P : X ⥤ PairTarget A.Carrier) (x : X) :
    (addChange (𝟙 A) P).hom.app x = 𝟙 _ :=
  NatTrans.congr_app (congrArg Iso.hom (add_id A)) (P.obj x)
end Orbifolds.CircleDescent
