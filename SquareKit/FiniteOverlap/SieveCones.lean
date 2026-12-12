import SquareKit.FiniteOverlap.Atomic
import SquareKit.FiniteOverlap.LocalSystems

/-! Recovering cones from their pointwise components on sieve members. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace AtomicConeAssembly
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone
variable {α I : Type} [PartialOrder I] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  (f : I → Finset α) (hf : StrictMono f)

theorem assemble_extract (P : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))) :
    assemble B f hf (extract B f hf P) = P := by
  apply ConstantConeRecovery.cone_ext (P := assemble B f hf (extract B f hf P)) (Q := P) rfl HEq.rfl
  apply heq_of_eq
  funext i j k h k₁
  apply Iso.ext
  funext p
  rfl

theorem extract_assemble (P : PointFamily B f) :
    extract B f hf (assemble B f hf P) = P := by
  funext p
  apply ConstantConeRecovery.cone_ext
    (P := extract B f hf (assemble B f hf P) p) (Q := P p) rfl HEq.rfl
  apply heq_of_eq
  funext i j k h k₁
  apply Iso.ext
  rfl

end AtomicConeAssembly

namespace AtomicConeHom
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone IndexedConeMapping
open AtomicConeAssembly
variable {α I : Type} [PartialOrder I] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  (f : I → Finset α) (hf : StrictMono f)
  {P Q : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))}

def toArrow (a : Arrow P Q) (p : α) : Arrow (extract B f hf P p) (extract B f hf Q p) where
  obj i := a.obj i.val ⟨p, i.property⟩
  edge {i j} h := (IndexedProduct.evaluation (fun q : f i.val => B q.val)
    ⟨p, i.property⟩).toPseudofunctor.map₂Iso (a.edge (show i.val < j.val from h))
  coherence {i j k} h k₁ := by
    apply Iso.ext
    have hc := congrArg (fun z => z.hom ⟨p, i.property⟩)
      (a.coherence (show i.val < j.val from h) (show j.val < k.val from k₁))
    dsimp only [leftPair, rightPair, IndexedConeReindex.diagram, IndexedConeReindex.core,
      AtomicIndexedDiagram.diagram, AtomicIndexedDiagram.core] at hc
    simp only [AtomicIndexedDiagram.comparison_naturality, AtomicIndexedDiagram.comparison_app] at hc
    dsimp only [leftPair, rightPair, ConstantIndexedCone.diagram, ConstantIndexedCone.core]
    simp only [ConstantIndexedCone.comparison_naturality, ConstantIndexedCone.comparison_app]
    dsimp +instances [extract, AtomicPointCone.cone, AtomicPointCone.pairs,
      IndexedConeReindex.cone, IndexedConeReindex.pairs,
      AtomicIndexedDiagram.restriction, IndexedProduct.reindex, IndexedProduct.evaluation,
      IndexedProduct.bicategory, IndexedProduct.categoryStruct, whiskerLeftIso, whiskerRightIso] at hc ⊢
    exact hc

def fromCore (a : ∀ p : α, Arrow (extract B f hf P p) (extract B f hf Q p)) : ArrowCore P Q where
  obj i p := (a p.val).obj ⟨i, p.property⟩
  edge {i j} h := Pi.isoMk (fun p : f i => (a p.val).edge
    (show (⟨i, p.property⟩ : PointIndex f p.val) < ⟨j, (hf h).le p.property⟩ from h))

theorem fromCore_coherence
    (a : ∀ p : α, Arrow (extract B f hf P p) (extract B f hf Q p))
    {i j k : I} (h : i < j) (k₁ : j < k) :
    leftPair (fromCore B f hf a) h k₁ = rightPair (fromCore B f hf a) h k₁ := by
    apply Iso.ext
    funext p
    have hc := congrArg Iso.hom ((a p.val).coherence
      (show (⟨i, p.property⟩ : PointIndex f p.val) < ⟨j, (hf h).le p.property⟩ from h)
      (show (⟨j, (hf h).le p.property⟩ : PointIndex f p.val) <
        ⟨k, (hf (lt_trans h k₁)).le p.property⟩ from k₁))
    exact hc

def fromArrow (a : ∀ p : α, Arrow (extract B f hf P p) (extract B f hf Q p)) : Arrow P Q where
  toArrowCore := fromCore B f hf a
  coherence := fromCore_coherence B f hf a

end AtomicConeHom

namespace AtomicConeHom
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone IndexedConeMapping
open AtomicConeAssembly
variable {α I : Type} [PartialOrder I] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  (f : I → Finset α) (hf : StrictMono f)
  {P Q : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))}

theorem arrow_ext {J : Type} [PartialOrder J] {F : Diagram J} {R S : Cone F}
    {a b : Arrow R S} (ho : a.obj = b.obj) (he : HEq (@a.edge) (@b.edge)) : a = b := by
  cases a with | mk a ac =>
    cases b with | mk b bc =>
      cases a; cases b; cases ho; cases he; rfl

theorem from_to (a : Arrow P Q) : fromArrow B f hf (toArrow B f hf a) = a := by
  apply arrow_ext rfl HEq.rfl

theorem to_from (a : ∀ p : α, Arrow (extract B f hf P p) (extract B f hf Q p)) :
    toArrow B f hf (fromArrow B f hf a) = a := by
  funext p
  apply arrow_ext rfl HEq.rfl

def toCell {a b : Arrow P Q} (m : Cell a b) (p : α) :
    Cell (toArrow B f hf a p) (toArrow B f hf b p) where
  obj i := m.obj i.val ⟨p, i.property⟩
  edge {i j} h := congrArg (fun z => z ⟨p, i.property⟩) (m.edge (show i.val < j.val from h))

def fromCell {a b : Arrow P Q}
    (m : ∀ p : α, Cell (toArrow B f hf a p) (toArrow B f hf b p)) : Cell a b where
  obj i p := (m p.val).obj ⟨i, p.property⟩
  edge {i j} h := by
    funext p
    exact (m p.val).edge
      (show (⟨i, p.property⟩ : PointIndex f p.val) < ⟨j, (hf h).le p.property⟩ from h)

def toHom (P Q : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))) :
    Arrow P Q ⥤ (∀ p : α, Arrow (extract B f hf P p) (extract B f hf Q p)) where
  obj := toArrow B f hf
  map := toCell B f hf

instance faithful (P Q : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))) :
    (toHom B f hf P Q).Faithful where
  map_injective h := by
    apply Cell.ext
    intro i
    funext p
    exact congrArg (fun m => (m p.val).obj ⟨i, p.property⟩) h

instance full (P Q : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))) :
    (toHom B f hf P Q).Full where
  map_surjective m := ⟨fromCell B f hf m, by
    funext p
    apply Cell.ext
    intro i
    rfl⟩

instance essSurj (P Q : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))) :
    (toHom B f hf P Q).EssSurj where
  mem_essImage a := ⟨fromArrow B f hf a, ⟨eqToIso (to_from B f hf a)⟩⟩

instance homEquivalence (P Q : Cone (IndexedConeReindex.diagram f hf (AtomicIndexedDiagram.diagram B))) :
    (toHom B f hf P Q).IsEquivalence where

end AtomicConeHom

namespace SieveMemberPoset
open CategoryTheory
variable {α : Type} [DecidableEq α] {U : Finset α} (S : Sieve U)

def Opens := {V : Finset α // ∃ h : V ⊆ U, S (homOfLE h)}
instance : PartialOrder (Opens S) := inferInstanceAs (PartialOrder (Subtype _))

def toSieve : Opens S ⥤ S.arrows.category where
  obj V := S.arrows.categoryMk (homOfLE V.property.choose) V.property.choose_spec
  map f := ObjectProperty.homMk (Over.homMk (homOfLE (leOfHom f)))

def fromSieve : S.arrows.category ⥤ Opens S where
  obj V := ⟨V.obj.left, ⟨leOfHom V.obj.hom, by
    convert V.property using 1; apply Subsingleton.elim⟩⟩
  map f := homOfLE (leOfHom f.hom.left)

noncomputable def equivalence : Opens S ≌ S.arrows.category where
  functor := toSieve S
  inverse := fromSieve S
  unitIso := NatIso.ofComponents (fun V => eqToIso (by apply Subtype.ext; rfl))
  counitIso := NatIso.ofComponents (fun V =>
    ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _) (by apply Subsingleton.elim)))

variable (p : α)
def PointOpens := {V : Opens S // p ∈ V.val}
instance : PartialOrder (PointOpens S p) := inferInstanceAs (PartialOrder (Subtype _))

def toMembers : PointOpens S p ⥤ SieveAtomIndex.Members S p where
  obj V := ⟨(toSieve S).obj V.val, V.property⟩
  map f := ObjectProperty.homMk ((toSieve S).map (homOfLE (leOfHom f)))

def fromMembers : SieveAtomIndex.Members S p ⥤ PointOpens S p where
  obj V := ⟨(fromSieve S).obj V.obj, V.property⟩
  map f := homOfLE (leOfHom ((fromSieve S).map f.hom))

noncomputable def pointEquivalence : PointOpens S p ≌ SieveAtomIndex.Members S p where
  functor := toMembers S p
  inverse := fromMembers S p
  unitIso := NatIso.ofComponents (fun V => eqToIso (by apply Subtype.ext; apply Subtype.ext; rfl))
  counitIso := NatIso.ofComponents (fun V =>
    ObjectProperty.isoMk _ (ObjectProperty.isoMk _ (Over.isoMk (Iso.refl _) (by apply Subsingleton.elim))))

def atom (hS : S ∈ FiniteDiscreteSite.topology U) (hp : p ∈ U) : PointOpens S p :=
  ⟨⟨{p}, ⟨Finset.singleton_subset_iff.mpr hp,
    (FiniteDiscreteSite.cover_iff_singletons S).mp hS p hp⟩⟩, Finset.mem_singleton_self p⟩

def atomInitial (hS : S ∈ FiniteDiscreteSite.topology U) (hp : p ∈ U) :
    Limits.IsInitial (atom S p hS hp) :=
  Limits.IsInitial.ofUniqueHom
    (fun V => homOfLE (Finset.singleton_subset_iff.mpr V.property))
    (by intros; apply Subsingleton.elim)

end SieveMemberPoset

namespace AtomicSieve
open CategoryTheory Bicategory SquareKit HigherCategory IndexedDiagram IndexedCone
open AtomicConeAssembly SieveMemberPoset
variable {α : Type} [DecidableEq α] (B : α → Type) [∀ p, Bicategory.{0,0} (B p)]
  {U : Finset α} (S : Sieve U) (hS : S ∈ FiniteDiscreteSite.topology U)

abbrev diagram := IndexedConeReindex.diagram (fun V : Opens S => V.val)
  (fun _ _ h => h) (AtomicIndexedDiagram.diagram B)

abbrev point (P : Cone (diagram B S)) (p : α) :=
  extract B (fun V : Opens S => V.val) (fun _ _ h => h) P p

def atomTerminal (p : U) :
    Limits.IsTerminal (show OrderDual (PointOpens S p.val) from atom S p.val hS p.property) :=
  Limits.IsTerminal.ofUniqueHom (fun V => homOfLE (Finset.singleton_subset_iff.mpr V.property))
    (by intros; apply Subsingleton.elim)

def pointEvaluation (p : U) := IndexedConeBicategory.evaluate
  (F := ConstantIndexedCone.diagram (I := PointOpens S p.val) (B := B p.val))
  (atom S p.val hS p.property)

theorem pointEvaluation_biequivalence (p : U) : IsBiequivalence (pointEvaluation B S hS p) :=
  ConstantConeEvaluation.evaluation_biequivalence _ (atomTerminal S hS p)

def evaluation : Pseudofunctor (Cone (diagram B S)) (AtomicIndexedDiagram.Fiber B U) :=
  IndexedProduct.assemble (fun p : U => B p.val) (fun p =>
    (IndexedConeBicategory.evaluate (F := diagram B S) (atom S p.val hS p.property).val).comp
      (IndexedProduct.evaluation (fun q : ({p.val} : Finset α) => B q.val)
        ⟨p.val, Finset.mem_singleton_self p.val⟩).toPseudofunctor)

variable (P Q : Cone (diagram B S))
abbrev pointHom (p : U) :=
  (pointEvaluation B S hS p).toPrelaxFunctor.mapFunctor (point B S P p.val) (point B S Q p.val)

instance pointHom_equivalence (p : U) : (pointHom B S hS P Q p).IsEquivalence :=
  (pointEvaluation_biequivalence B S hS p).2 _ _

def familyHom : (∀ p : α, IndexedConeMapping.Arrow (point B S P p) (point B S Q p)) ⥤
    ((evaluation B S hS).obj P ⟶ (evaluation B S hS).obj Q) where
  obj a p := (pointHom B S hS P Q p).obj (a p.val)
  map m p := (pointHom B S hS P Q p).map (m p.val)

instance familyFaithful : (familyHom B S hS P Q).Faithful where
  map_injective {a b} {m n} h := by
    funext p
    by_cases hp : p ∈ U
    · let := pointHom_equivalence B S hS P Q ⟨p, hp⟩
      exact (pointHom B S hS P Q ⟨p, hp⟩).map_injective
        (congrArg (fun z => z ⟨p, hp⟩) h)
    · apply IndexedConeMapping.Cell.ext
      intro i
      exact False.elim (hp (i.val.property.choose i.property))

end AtomicSieve

end SquareKit.FiniteOverlap
