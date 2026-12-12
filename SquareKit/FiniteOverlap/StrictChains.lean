import Mathlib.CategoryTheory.Bicategory.Coherence
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import SquareKit.FiniteHigherCompletion
import SquareKit.FiniteHigherDescent
import SquareKit.PseudofunctorMapping
import SquareKit.FiniteOverlap.Cones

/-! Extension of strict chains to normalized pseudofunctors. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace StrictChainExtension
open CategoryTheory Bicategory
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]

structure Data where
  obj : I → B
  edge {i j : I} : i < j → (obj i ⟶ obj j)
  pair {i j k : I} (hij : i < j) (hjk : j < k) :
    edge (lt_trans hij hjk) ≅ edge hij ≫ edge hjk
  assoc {i j k l : I} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    (pair (lt_trans hij hjk) hkl).hom ≫ (pair hij hjk).hom ▷ edge hkl ≫
      (α_ (edge hij) (edge hjk) (edge hkl)).hom =
    (pair hij (lt_trans hjk hkl)).hom ≫ edge hij ◁ (pair hjk hkl).hom

theorem unitPair_eq {b : B} {u : b ⟶ b} (e : u = 𝟙 b) :
    (λ_ u).symm ≪≫ whiskerRightIso (eqToIso e).symm u =
      (ρ_ u).symm ≪≫ whiskerLeftIso u (eqToIso e).symm := by
  subst u
  apply Iso.ext
  dsimp [whiskerRightIso, whiskerLeftIso]
  bicategory

def transportPair {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : a ⟶ c}
    (ef : f = f') (eg : g = g') (eh : h = h') (q : h' ≅ f' ≫ g') : h ≅ f ≫ g :=
  eqToIso eh ≪≫ q ≪≫ whiskerRightIso (eqToIso ef).symm g' ≪≫
    whiskerLeftIso f (eqToIso eg).symm

theorem transport_assoc {a b c d : B}
    {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : c ⟶ d}
    {p p' : a ⟶ c} {q q' : b ⟶ d} {r r' : a ⟶ d}
    (ef : f = f') (eg : g = g') (eh : h = h')
    (ep : p = p') (eq : q = q') (er : r = r')
    (A : p' ≅ f' ≫ g') (B' : q' ≅ g' ≫ h')
    (C : r' ≅ p' ≫ h') (E : r' ≅ f' ≫ q')
    (law : C.hom ≫ A.hom ▷ h' ≫ (α_ f' g' h').hom = E.hom ≫ f' ◁ B'.hom) :
    (transportPair ep eh er C).hom ≫ (transportPair ef eg ep A).hom ▷ h ≫
      (α_ f g h).hom =
    (transportPair ef eq er E).hom ≫ f ◁ (transportPair eg eh eq B').hom := by
  subst f'; subst g'; subst h'; subst p'; subst q'; subst r'
  simpa [transportPair] using law

def leftUnitPair {a b : B} {u : a ⟶ a} (e : u = 𝟙 a) (f : a ⟶ b) : f ≅ u ≫ f :=
  (λ_ f).symm ≪≫ whiskerRightIso (eqToIso e).symm f

def rightUnitPair {a b : B} {u : b ⟶ b} (e : u = 𝟙 b) (f : a ⟶ b) : f ≅ f ≫ u :=
  (ρ_ f).symm ≪≫ whiskerLeftIso f (eqToIso e).symm

theorem assoc_left_unit {a b c : B} {u : a ⟶ a} (e : u = 𝟙 a)
    {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (q : h ≅ f ≫ g) :
    q.hom ≫ (leftUnitPair e f).hom ▷ g ≫ (α_ u f g).hom =
      (leftUnitPair e h).hom ≫ u ◁ q.hom := by
  subst u
  simp [leftUnitPair, Category.assoc]

theorem assoc_middle_unit {a b c : B} {u : b ⟶ b} (e : u = 𝟙 b)
    {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (q : h ≅ f ≫ g) :
    q.hom ≫ (rightUnitPair e f).hom ▷ g ≫ (α_ f u g).hom =
      q.hom ≫ f ◁ (leftUnitPair e g).hom := by
  subst u
  simp [leftUnitPair, rightUnitPair]

theorem assoc_right_unit {a b c : B} {u : c ⟶ c} (e : u = 𝟙 c)
    {f : a ⟶ b} {g : b ⟶ c} {h : a ⟶ c} (q : h ≅ f ≫ g) :
    (rightUnitPair e h).hom ≫ q.hom ▷ u ≫ (α_ f g u).hom =
      q.hom ≫ f ◁ (rightUnitPair e g).hom := by
  subst u
  simp [rightUnitPair, Category.assoc]

theorem leftUnitPair_cancel {a b : B} {u : a ⟶ a} (e : u = 𝟙 a) (f : a ⟶ b) :
    (leftUnitPair e f).hom ≫ (eqToIso e).hom ▷ f ≫ (λ_ f).hom = 𝟙 f := by
  subst u
  simp [leftUnitPair]

theorem rightUnitPair_cancel {a b : B} {u : b ⟶ b} (e : u = 𝟙 b) (f : a ⟶ b) :
    (rightUnitPair e f).hom ≫ f ◁ (eqToIso e).hom ≫ (ρ_ f).hom = 𝟙 f := by
  subst u
  simp [rightUnitPair]

namespace Data
variable (D : Data (I := I) (B := B))
def map {i j : I} (f : i ⟶ j) : D.obj i ⟶ D.obj j := by
  classical
  exact if h : i = j then eqToHom (congrArg D.obj h) else D.edge (lt_of_le_of_ne (leOfHom f) h)

@[simp] theorem map_id (i : I) : D.map (𝟙 i) = 𝟙 (D.obj i) := by simp [map]
@[simp] theorem map_strict {i j : I} (h : i < j) : D.map (homOfLE h.le) = D.edge h := by
  simp [map, ne_of_lt h]

def mapComp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) : D.map (f ≫ g) ≅ D.map f ≫ D.map g := by
  classical
  by_cases hij : i = j
  · subst j
    exact eqToIso (congrArg D.map (Subsingleton.elim (f ≫ g) g)) ≪≫
      (λ_ (D.map g)).symm ≪≫ whiskerRightIso
        (eqToIso (by simpa only [show f = 𝟙 i from Subsingleton.elim _ _] using D.map_id i)).symm _
  · by_cases hjk : j = k
    · subst k
      exact eqToIso (congrArg D.map (Subsingleton.elim (f ≫ g) f)) ≪≫
        (ρ_ (D.map f)).symm ≪≫ whiskerLeftIso _
          (eqToIso (by simpa only [show g = 𝟙 j from Subsingleton.elim _ _] using D.map_id j)).symm
    · have h₁ := lt_of_le_of_ne (leOfHom f) hij
      have h₂ := lt_of_le_of_ne (leOfHom g) hjk
      exact eqToIso (by simp [map, ne_of_lt (lt_trans h₁ h₂)]) ≪≫ D.pair h₁ h₂ ≪≫
        whiskerRightIso (eqToIso (by simp [map, hij])).symm _ ≪≫
        whiskerLeftIso _ (eqToIso (by simp [map, hjk])).symm

@[simp] theorem mapComp_id_left {i j : I} (f : i ⟶ j) :
    D.mapComp (𝟙 i) f = (λ_ (D.map f)).symm ≪≫
      whiskerRightIso (eqToIso (D.map_id i)).symm _ := by
  simp [mapComp]

@[simp] theorem mapComp_id_right {i j : I} (f : i ⟶ j) :
    D.mapComp f (𝟙 j) = (ρ_ (D.map f)).symm ≪≫
      whiskerLeftIso _ (eqToIso (D.map_id j)).symm := by
  classical
  by_cases h : i = j
  · subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    subst f
    rw [mapComp_id_left]
    exact unitPair_eq (D.map_id i)
  · simp [mapComp, h]

theorem mapComp_strict {i j k : I} (hij : i < j) (hjk : j < k) :
    D.mapComp (homOfLE hij.le) (homOfLE hjk.le) =
      transportPair (D.map_strict hij) (D.map_strict hjk) (D.map_strict (lt_trans hij hjk))
        (D.pair hij hjk) := by
  simp only [mapComp, transportPair, dite_eq_right (ne_of_lt hij), dite_eq_right (ne_of_lt hjk)]

theorem mapComp_assoc {i j k l : I} (f : i ⟶ j) (g : j ⟶ k) (h : k ⟶ l) :
    (D.mapComp (f ≫ g) h).hom ≫ (D.mapComp f g).hom ▷ D.map h ≫
      (α_ (D.map f) (D.map g) (D.map h)).hom =
    (D.mapComp f (g ≫ h)).hom ≫ D.map f ◁ (D.mapComp g h).hom := by
  classical
  by_cases hij : i = j
  · subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    subst f
    rw [mapComp_id_left, mapComp_id_left]
    exact assoc_left_unit (D.map_id i) (D.mapComp g h)
  · by_cases hjk : j = k
    · subst k
      have hg : g = 𝟙 j := Subsingleton.elim _ _
      subst g
      rw [mapComp_id_right, mapComp_id_left]
      exact assoc_middle_unit (D.map_id j) (D.mapComp f h)
    · by_cases hkl : k = l
      · subst l
        have hh : h = 𝟙 k := Subsingleton.elim _ _
        subst h
        rw [mapComp_id_right, mapComp_id_right]
        exact assoc_right_unit (D.map_id k) (D.mapComp f g)
      · have h₁ := lt_of_le_of_ne (leOfHom f) hij
        have h₂ := lt_of_le_of_ne (leOfHom g) hjk
        have h₃ := lt_of_le_of_ne (leOfHom h) hkl
        have e₁ : f = homOfLE h₁.le := Subsingleton.elim _ _
        have e₂ : g = homOfLE h₂.le := Subsingleton.elim _ _
        have e₃ : h = homOfLE h₃.le := Subsingleton.elim _ _
        subst f; subst g; subst h
        simp only [homOfLE_comp]
        rw [D.mapComp_strict (lt_trans h₁ h₂) h₃, D.mapComp_strict h₁ h₂,
          D.mapComp_strict h₁ (lt_trans h₂ h₃), D.mapComp_strict h₂ h₃]
        exact transport_assoc (D.map_strict h₁) (D.map_strict h₂) (D.map_strict h₃)
          (D.map_strict (lt_trans h₁ h₂)) (D.map_strict (lt_trans h₂ h₃))
          (D.map_strict (lt_trans h₁ (lt_trans h₂ h₃))) _ _ _ _ (D.assoc h₁ h₂ h₃)

def pseudofunctor : Pseudofunctor (LocallyDiscrete I) B :=
  LocallyDiscrete.mkPseudofunctor D.obj D.map (fun i => eqToIso (D.map_id i)) D.mapComp
    (fun f g h => by
      have law := congrArg (fun z => z ≫ D.map f ◁ (D.mapComp g h).inv ≫
        (D.mapComp f (g ≫ h)).inv) (D.mapComp_assoc f g h)
      simpa [Category.assoc, ← whiskerLeft_comp] using law)
    (fun f => by
      rw [D.mapComp_id_left]
      exact leftUnitPair_cancel (D.map_id _) (D.map f))
    (fun f => by
      rw [D.mapComp_id_right]
      exact rightUnitPair_cancel (D.map_id _) (D.map f))

end Data
end StrictChainExtension
namespace ConstantConeExtension
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone HigherCategory
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]
  (D : StrictChainExtension.Data (I := OrderDual I) (B := B))
  (hD : ∀ {i j : OrderDual I} (h : i < j), IsEquivalenceArrow (D.edge h))

def pairs : Pair (ConstantIndexedCone.core (I := I) (B := B)) where
  obj i := D.obj i
  edge h := D.edge h
  edge_isEquivalenceArrow h := hD h
  pair hij hjk := (λ_ _) ≪≫ D.pair hjk hij

def cone : Cone (ConstantIndexedCone.diagram (I := I) (B := B)) where
  toPair := pairs D hD
  coherence hij hjk hkl := by
    apply Iso.ext
    dsimp only [leftRoute, rightRoute, pairs, ConstantIndexedCone.diagram]
    simp only [ConstantIndexedCone.component_identity]
    dsimp only [ConstantIndexedCone.core]
    simp only [ConstantIndexedCone.comparison_naturality, ConstantIndexedCone.comparison_app]
    dsimp +instances [whiskerLeftIso, whiskerRightIso]
    have h := D.assoc hkl hjk hij
    simp [Category.assoc] at *
    rw [h]
    exact (Category.id_comp _).symm

end ConstantConeExtension

namespace ConstantConeRestriction
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone HigherCategory
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]
  (P : Cone (ConstantIndexedCone.diagram (I := I) (B := B)))

def restriction : StrictChainExtension.Data (I := OrderDual I) (B := B) where
  obj i := P.obj i
  edge h := P.edge h
  pair hij hjk := (λ_ _).symm ≪≫ P.pair hjk hij
  assoc hij hjk hkl := by
    have h := congrArg Iso.hom (P.coherence hkl hjk hij)
    dsimp only [leftRoute, rightRoute, ConstantIndexedCone.diagram] at h
    simp only [ConstantIndexedCone.component_identity] at h
    dsimp only [ConstantIndexedCone.core] at h
    simp only [ConstantIndexedCone.comparison_naturality, ConstantIndexedCone.comparison_app] at h
    dsimp +instances [whiskerLeftIso, whiskerRightIso] at h ⊢
    simp [Category.assoc] at h ⊢
    exact (cancel_epi _).mp ((cancel_epi _).mp (h.trans (Category.id_comp _)).symm)

end ConstantConeRestriction

namespace ConstantConeRecovery
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone HigherCategory
open ConstantConeExtension ConstantConeRestriction
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]

theorem data_ext {D E : StrictChainExtension.Data (I := I) (B := B)}
    (ho : D.obj = E.obj) (he : HEq (@D.edge) (@E.edge)) (hp : HEq (@D.pair) (@E.pair)) : D = E := by
  cases D; cases E; cases ho; cases he; cases hp; rfl

theorem cone_ext {F : Diagram I} {P Q : Cone F}
    (ho : P.obj = Q.obj) (he : HEq (@P.edge) (@Q.edge)) (hp : HEq (@P.pair) (@Q.pair)) : P = Q := by
  cases P with | mk p pc =>
    cases Q with | mk q qc =>
      cases p; cases q; cases ho; cases he; cases hp; rfl

theorem restriction_extension (D : StrictChainExtension.Data (I := OrderDual I) (B := B))
    (hD : ∀ {i j : OrderDual I} (h : i < j), IsEquivalenceArrow (D.edge h)) :
    restriction (cone D hD) = D := by
  apply data_ext (D := restriction (cone D hD)) (E := D) rfl HEq.rfl
  apply heq_of_eq
  funext i j k hij hjk
  apply Iso.ext
  simp [restriction, cone, pairs]

theorem extension_restriction (P : Cone (ConstantIndexedCone.diagram (I := I) (B := B))) :
    cone (restriction P) (fun h => P.edge_isEquivalenceArrow h) = P := by
  apply cone_ext (P := cone (restriction P) (fun h => P.edge_isEquivalenceArrow h)) (Q := P) rfl HEq.rfl
  apply heq_of_eq
  funext i j k hij hjk
  apply Iso.ext
  simp [restriction, cone, pairs]

end ConstantConeRecovery

end SquareKit.FiniteOverlap
