import SquareKit.FiniteOverlap.StrictChains

/-! Extension and recovery on arrows and cells. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace StrictChainArrow
open CategoryTheory Bicategory StrictChainExtension
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]

structure Arrow (D E : Data (I := I) (B := B)) where
  obj (i : I) : D.obj i ⟶ E.obj i
  edge {i j : I} (h : i < j) : D.edge h ≫ obj j ≅ obj i ≫ E.edge h
  pair {i j k : I} (hij : i < j) (hjk : j < k) :
    (edge (lt_trans hij hjk)).hom ≫ obj i ◁ (E.pair hij hjk).hom =
      (D.pair hij hjk).hom ▷ obj k ≫ (α_ _ _ _).hom ≫
        D.edge hij ◁ (edge hjk).hom ≫ (α_ _ _ _).inv ≫
        (edge hij).hom ▷ E.edge hjk ≫ (α_ _ _ _).hom

def unitSquare {x y : B} {u : x ⟶ x} {v : y ⟶ y}
    (eu : u = 𝟙 x) (ev : v = 𝟙 y) (a : x ⟶ y) : u ≫ a ≅ a ≫ v :=
  whiskerRightIso (eqToIso eu) a ≪≫ λ_ a ≪≫ (ρ_ a).symm ≪≫
    whiskerLeftIso a (eqToIso ev).symm

def transportSquare {x y x' y' : B} {f f' : x ⟶ y} {g g' : x' ⟶ y'}
    (ef : f = f') (eg : g = g') {a : x ⟶ x'} {b : y ⟶ y'}
    (q : f' ≫ b ≅ a ≫ g') : f ≫ b ≅ a ≫ g :=
  whiskerRightIso (eqToIso ef) b ≪≫ q ≪≫ whiskerLeftIso a (eqToIso eg).symm

theorem unitSquare_id {x y : B} {u : x ⟶ x} {v : y ⟶ y}
    (eu : u = 𝟙 x) (ev : v = 𝟙 y) (a : x ⟶ y) :
    (unitSquare eu ev a).hom ≫ a ◁ (eqToIso ev).hom =
      (eqToIso eu).hom ▷ a ≫ (λ_ a).hom ≫ (ρ_ a).inv := by
  subst u; subst v
  simp [unitSquare]

theorem square_comp_left_unit {x y x' y' : B} {u : x ⟶ x} {v : x' ⟶ x'}
    (eu : u = 𝟙 x) (ev : v = 𝟙 x') {f : x ⟶ y} {g : x' ⟶ y'}
    {a : x ⟶ x'} {b : y ⟶ y'} (q : f ≫ b ≅ a ≫ g) :
    q.hom ≫ a ◁ (leftUnitPair ev g).hom =
      (leftUnitPair eu f).hom ▷ b ≫ (α_ _ _ _).hom ≫
        u ◁ q.hom ≫ (α_ _ _ _).inv ≫
        (unitSquare eu ev a).hom ▷ g ≫ (α_ _ _ _).hom := by
  subst u; subst v
  simp [unitSquare, leftUnitPair, Category.assoc]

theorem square_comp_right_unit {x y x' y' : B} {u : y ⟶ y} {v : y' ⟶ y'}
    (eu : u = 𝟙 y) (ev : v = 𝟙 y') {f : x ⟶ y} {g : x' ⟶ y'}
    {a : x ⟶ x'} {b : y ⟶ y'} (q : f ≫ b ≅ a ≫ g) :
    q.hom ≫ a ◁ (rightUnitPair ev g).hom =
      (rightUnitPair eu f).hom ▷ b ≫ (α_ _ _ _).hom ≫
        f ◁ (unitSquare eu ev b).hom ≫ (α_ _ _ _).inv ≫
        q.hom ▷ v ≫ (α_ _ _ _).hom := by
  subst u; subst v
  simp [unitSquare, rightUnitPair, Category.assoc]

theorem transport_square_comp
    {x y z x' y' z' : B}
    {f f₀ : x ⟶ y} {g g₀ : y ⟶ z} {h h₀ : x ⟶ z}
    {f' f₁ : x' ⟶ y'} {g' g₁ : y' ⟶ z'} {h' h₁ : x' ⟶ z'}
    (ef : f = f₀) (eg : g = g₀) (eh : h = h₀)
    (ef' : f' = f₁) (eg' : g' = g₁) (eh' : h' = h₁)
    {a : x ⟶ x'} {b : y ⟶ y'} {c : z ⟶ z'}
    (qf : f₀ ≫ b ≅ a ≫ f₁) (qg : g₀ ≫ c ≅ b ≫ g₁) (qh : h₀ ≫ c ≅ a ≫ h₁)
    (p : h₀ ≅ f₀ ≫ g₀) (p' : h₁ ≅ f₁ ≫ g₁)
    (law : qh.hom ≫ a ◁ p'.hom = p.hom ▷ c ≫ (α_ _ _ _).hom ≫
      f₀ ◁ qg.hom ≫ (α_ _ _ _).inv ≫ qf.hom ▷ g₁ ≫ (α_ _ _ _).hom) :
    (transportSquare eh eh' qh).hom ≫ a ◁ (transportPair ef' eg' eh' p').hom =
      (transportPair ef eg eh p).hom ▷ c ≫ (α_ _ _ _).hom ≫
        f ◁ (transportSquare eg eg' qg).hom ≫ (α_ _ _ _).inv ≫
        (transportSquare ef ef' qf).hom ▷ g' ≫ (α_ _ _ _).hom := by
  subst f₀; subst g₀; subst h₀; subst f₁; subst g₁; subst h₁
  simpa [transportSquare, transportPair] using law

namespace Arrow
variable {D E : Data (I := I) (B := B)} (a : Arrow D E)
def naturality {i j : I} (f : i ⟶ j) : D.map f ≫ a.obj j ≅ a.obj i ≫ E.map f := by
  classical
  by_cases h : i = j
  · subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    subst f
    exact unitSquare (D.map_id i) (E.map_id i) (a.obj i)
  · exact transportSquare (by simp [Data.map, h]) (by simp [Data.map, h])
      (a.edge (lt_of_le_of_ne (leOfHom f) h))

theorem naturality_id (i : I) :
    a.naturality (𝟙 i) = unitSquare (D.map_id i) (E.map_id i) (a.obj i) := by
  simp [naturality]

theorem naturality_strict {i j : I} (h : i < j) :
    a.naturality (homOfLE h.le) = transportSquare (D.map_strict h) (E.map_strict h) (a.edge h) := by
  simp only [naturality, dite_eq_right (ne_of_lt h)]

theorem naturality_comp {i j k : I} (f : i ⟶ j) (g : j ⟶ k) :
    (a.naturality (f ≫ g)).hom ≫ a.obj i ◁ (E.mapComp f g).hom =
      (D.mapComp f g).hom ▷ a.obj k ≫ (α_ _ _ _).hom ≫
        D.map f ◁ (a.naturality g).hom ≫ (α_ _ _ _).inv ≫
        (a.naturality f).hom ▷ E.map g ≫ (α_ _ _ _).hom := by
  classical
  by_cases hij : i = j
  · subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    subst f
    rw [D.mapComp_id_left, E.mapComp_id_left, a.naturality_id]
    exact square_comp_left_unit (D.map_id i) (E.map_id i) (a.naturality g)
  · by_cases hjk : j = k
    · subst k
      have hg : g = 𝟙 j := Subsingleton.elim _ _
      subst g
      rw [D.mapComp_id_right, E.mapComp_id_right, a.naturality_id]
      exact square_comp_right_unit (D.map_id j) (E.map_id j) (a.naturality f)
    · have h₁ := lt_of_le_of_ne (leOfHom f) hij
      have h₂ := lt_of_le_of_ne (leOfHom g) hjk
      have e₁ : f = homOfLE h₁.le := Subsingleton.elim _ _
      have e₂ : g = homOfLE h₂.le := Subsingleton.elim _ _
      subst f; subst g
      simp only [homOfLE_comp]
      rw [a.naturality_strict, a.naturality_strict, a.naturality_strict,
        D.mapComp_strict, E.mapComp_strict]
      exact transport_square_comp (D.map_strict h₁) (D.map_strict h₂)
        (D.map_strict (lt_trans h₁ h₂)) (E.map_strict h₁) (E.map_strict h₂)
        (E.map_strict (lt_trans h₁ h₂)) _ _ _ _ _ (a.pair h₁ h₂)

def extension : D.pseudofunctor ⟶ E.pseudofunctor where
  app i := a.obj i.as
  naturality f := a.naturality f.as
  naturality_naturality η := by
    obtain rfl := LocallyDiscrete.eq_of_hom η
    have hη : η = 𝟙 _ := Subsingleton.elim _ _
    subst η
    simp
  naturality_id i := by
    change (a.naturality (𝟙 i.as)).hom ≫ a.obj i.as ◁ (eqToIso (E.map_id i.as)).hom =
      (eqToIso (D.map_id i.as)).hom ▷ a.obj i.as ≫ (λ_ _).hom ≫ (ρ_ _).inv
    rw [a.naturality_id]
    exact unitSquare_id (D.map_id i.as) (E.map_id i.as) (a.obj i.as)
  naturality_comp f g := a.naturality_comp f.as g.as

end Arrow
end StrictChainArrow

namespace StrictChainCell
open CategoryTheory Bicategory StrictChainExtension StrictChainArrow
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]
variable {D E : Data (I := I) (B := B)}

structure Cell (a b : Arrow D E) where
  obj (i : I) : a.obj i ⟶ b.obj i
  edge {i j : I} (h : i < j) :
    D.edge h ◁ obj j ≫ (b.edge h).hom = (a.edge h).hom ≫ obj i ▷ E.edge h

theorem unit_cell {x y : B} {u : x ⟶ x} {v : y ⟶ y}
    (eu : u = 𝟙 x) (ev : v = 𝟙 y) {a b : x ⟶ y} (m : a ⟶ b) :
    u ◁ m ≫ (unitSquare eu ev b).hom = (unitSquare eu ev a).hom ≫ m ▷ v := by
  subst u; subst v
  simp [unitSquare]

theorem transport_cell {x y x' y' : B} {f f' : x ⟶ y} {g g' : x' ⟶ y'}
    (ef : f = f') (eg : g = g')
    {a a' : x ⟶ x'} {b b' : y ⟶ y'}
    (q : f' ≫ b ≅ a ≫ g') (r : f' ≫ b' ≅ a' ≫ g')
    (m : a ⟶ a') (n : b ⟶ b')
    (law : f' ◁ n ≫ r.hom = q.hom ≫ m ▷ g') :
    f ◁ n ≫ (transportSquare ef eg r).hom = (transportSquare ef eg q).hom ≫ m ▷ g := by
  subst f'; subst g'
  simpa [transportSquare] using law

namespace Cell
variable {a b : Arrow D E} (m : Cell a b)
theorem naturality {i j : I} (f : i ⟶ j) :
    D.map f ◁ m.obj j ≫ (b.naturality f).hom =
      (a.naturality f).hom ≫ m.obj i ▷ E.map f := by
  classical
  by_cases h : i = j
  · subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    subst f
    rw [a.naturality_id, b.naturality_id]
    exact unit_cell (D.map_id i) (E.map_id i) (m.obj i)
  · have hij := lt_of_le_of_ne (leOfHom f) h
    have hf : f = homOfLE hij.le := Subsingleton.elim _ _
    subst f
    rw [a.naturality_strict, b.naturality_strict]
    exact transport_cell (D.map_strict hij) (E.map_strict hij) _ _ _ _ (m.edge hij)

def extension : a.extension ⟶ b.extension where
  as := {
    app i := m.obj i.as
    naturality f := m.naturality f.as
  }

end Cell
end StrictChainCell

namespace StrictChainCell
open CategoryTheory Bicategory StrictChainExtension StrictChainArrow
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]
variable {D E : Data (I := I) (B := B)} {a b : Arrow D E}

theorem transport_cell_iff {x y x' y' : B} {f f' : x ⟶ y} {g g' : x' ⟶ y'}
    (ef : f = f') (eg : g = g')
    {a a' : x ⟶ x'} {b b' : y ⟶ y'}
    (q : f' ≫ b ≅ a ≫ g') (r : f' ≫ b' ≅ a' ≫ g')
    (m : a ⟶ a') (n : b ⟶ b') :
    (f ◁ n ≫ (transportSquare ef eg r).hom = (transportSquare ef eg q).hom ≫ m ▷ g) ↔
      f' ◁ n ≫ r.hom = q.hom ≫ m ▷ g' := by
  subst f'; subst g'
  simp [transportSquare]

def restriction (m : a.extension ⟶ b.extension) : Cell a b where
  obj i := m.as.app ⟨i⟩
  edge h := by
    have law := m.as.naturality (homOfLE h.le).toLoc
    change D.map (homOfLE h.le) ◁ _ ≫ (b.naturality (homOfLE h.le)).hom =
      (a.naturality (homOfLE h.le)).hom ≫ _ ▷ E.map (homOfLE h.le) at law
    rw [a.naturality_strict h, b.naturality_strict h] at law
    exact (transport_cell_iff (D.map_strict h) (E.map_strict h) _ _ _ _).mp law

@[ext] theorem Cell.ext {m n : Cell a b} (h : ∀ i, m.obj i = n.obj i) : m = n := by
  have h' := funext h
  cases m; cases n; cases h'; rfl

theorem restriction_extension (m : Cell a b) : restriction m.extension = m :=
  Cell.ext (fun _ => rfl)

theorem extension_restriction (m : a.extension ⟶ b.extension) : (restriction m).extension = m := by
  ext i
  rfl

end StrictChainCell

namespace StrictChainArrowRecovery
open CategoryTheory Bicategory StrictChainExtension StrictChainArrow
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]
variable {D E : Data (I := I) (B := B)}

theorem transportPair_cancel {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} {h h' : a ⟶ c}
    (ef : f = f') (eg : g = g') (eh : h = h') (q : h' ≅ f' ≫ g') :
    transportPair ef.symm eg.symm eh.symm (transportPair ef eg eh q) = q := by
  subst f'; subst g'; subst h'
  ext
  simp [transportPair]

theorem transportSquare_cancel {x y x' y' : B} {f f' : x ⟶ y} {g g' : x' ⟶ y'}
    (ef : f = f') (eg : g = g') {a : x ⟶ x'} {b : y ⟶ y'}
    (q : f' ≫ b ≅ a ≫ g') :
    transportSquare ef.symm eg.symm (transportSquare ef eg q) = q := by
  subst f'; subst g'
  ext
  simp [transportSquare]

def restriction (a : D.pseudofunctor ⟶ E.pseudofunctor) : Arrow D E where
  obj i := a.app ⟨i⟩
  edge h := transportSquare (D.map_strict h).symm (E.map_strict h).symm
    (a.naturality (homOfLE h.le).toLoc)
  pair hij hjk := by
    have law := a.naturality_comp (homOfLE hij.le).toLoc (homOfLE hjk.le).toLoc
    simp only [← Quiver.Hom.comp_toLoc, homOfLE_comp] at law
    have moved := transport_square_comp
      (D.map_strict hij).symm (D.map_strict hjk).symm (D.map_strict (lt_trans hij hjk)).symm
      (E.map_strict hij).symm (E.map_strict hjk).symm (E.map_strict (lt_trans hij hjk)).symm
      (a.naturality (homOfLE hij.le).toLoc) (a.naturality (homOfLE hjk.le).toLoc)
      (a.naturality (homOfLE (lt_trans hij hjk).le).toLoc)
      (D.mapComp (homOfLE hij.le) (homOfLE hjk.le))
      (E.mapComp (homOfLE hij.le) (homOfLE hjk.le)) law
    simpa only [D.mapComp_strict hij hjk, E.mapComp_strict hij hjk, transportPair_cancel] using moved

theorem arrow_ext {a b : Arrow D E} (hobj : a.obj = b.obj) (hedge : HEq (@a.edge) (@b.edge)) : a = b := by
  cases a; cases b; cases hobj; cases hedge; rfl

theorem strong_ext {F G : Pseudofunctor (LocallyDiscrete I) B} {a b : F ⟶ G}
    (happ : a.app = b.app) (hnat : HEq (@a.naturality) (@b.naturality)) : a = b := by
  cases a; cases b; cases happ; cases hnat; rfl

theorem restriction_extension (a : Arrow D E) : restriction a.extension = a := by
  apply arrow_ext (a := restriction a.extension) (b := a) rfl
  apply heq_of_eq
  funext i j h
  change transportSquare (D.map_strict h).symm (E.map_strict h).symm
    (a.naturality (homOfLE h.le)) = a.edge h
  rw [a.naturality_strict h]
  exact transportSquare_cancel _ _ _

theorem extension_restriction (a : D.pseudofunctor ⟶ E.pseudofunctor) :
    (restriction a).extension = a := by
  apply strong_ext (a := (restriction a).extension) (b := a) rfl
  apply heq_of_eq
  funext i j f
  rcases i with ⟨i⟩
  rcases j with ⟨j⟩
  rcases f with ⟨f⟩
  change (restriction a).naturality f = a.naturality f.toLoc
  classical
  by_cases h : i = j
  · subst j
    have hf : f = 𝟙 i := Subsingleton.elim _ _
    subst f
    rw [(restriction a).naturality_id]
    exact (a.naturality_id_iso ⟨i⟩).symm
  · have hij := lt_of_le_of_ne (leOfHom f) h
    have hf : f = homOfLE hij.le := Subsingleton.elim _ _
    subst f
    rw [(restriction a).naturality_strict hij]
    exact transportSquare_cancel (D.map_strict hij).symm (E.map_strict hij).symm _

end StrictChainArrowRecovery

namespace StrictChainHom
open CategoryTheory Bicategory StrictChainExtension StrictChainArrow StrictChainCell
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]
variable {D E : Data (I := I) (B := B)}

def cellId (a : Arrow D E) : Cell a a where
  obj i := 𝟙 (a.obj i)
  edge _ := by simp

def cellComp {a b c : Arrow D E} (m : Cell a b) (n : Cell b c) : Cell a c where
  obj i := m.obj i ≫ n.obj i
  edge h := by
    simp only [whiskerLeft_comp, comp_whiskerRight]
    exact SquareKit.FiniteHigherCell.square_comp (m.edge h).symm (n.edge h).symm |>.symm

instance homCategory : Category (Arrow D E) where
  Hom := Cell
  id := cellId
  comp := cellComp
  id_comp _ := Cell.ext (fun _ => Category.id_comp _)
  comp_id _ := Cell.ext (fun _ => Category.comp_id _)
  assoc _ _ _ := Cell.ext (fun _ => Category.assoc _ _ _)

def extensionHom : Arrow D E ⥤ (D.pseudofunctor ⟶ E.pseudofunctor) where
  obj := Arrow.extension
  map := Cell.extension
  map_id a := by ext i; rfl
  map_comp m n := by ext i; rfl

instance extensionHom_faithful : (extensionHom (D := D) (E := E)).Faithful where
  map_injective h := by
    apply Cell.ext
    intro i
    exact congrArg (fun m => m.as.app ⟨i⟩) h

instance extensionHom_full : (extensionHom (D := D) (E := E)).Full where
  map_surjective m := ⟨StrictChainCell.restriction m, StrictChainCell.extension_restriction m⟩

instance extensionHom_essSurj : (extensionHom (D := D) (E := E)).EssSurj where
  mem_essImage a := ⟨StrictChainArrowRecovery.restriction a,
    ⟨eqToIso (StrictChainArrowRecovery.extension_restriction a)⟩⟩

instance extensionHom_isEquivalence : (extensionHom (D := D) (E := E)).IsEquivalence where

end StrictChainHom

namespace ConstantConeHom
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone HigherCategory
open ConstantConeRestriction
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]
  {P Q : Cone (ConstantIndexedCone.diagram (I := I) (B := B))}

def toArrow (a : IndexedConeMapping.Arrow P Q) :
    StrictChainArrow.Arrow (restriction P) (restriction Q) where
  obj i := a.obj i
  edge h := a.edge h
  pair hij hjk := by
    have h := congrArg Iso.hom (a.coherence hjk hij)
    dsimp only [IndexedConeMapping.leftPair, IndexedConeMapping.rightPair,
      ConstantIndexedCone.diagram, ConstantIndexedCone.core] at h
    simp only [ConstantIndexedCone.comparison_naturality,
      ConstantIndexedCone.comparison_app] at h
    dsimp +instances [restriction, whiskerLeftIso, whiskerRightIso] at h ⊢
    simp [Category.assoc] at h ⊢
    apply (Iso.eq_inv_comp (λ_ _)).mpr
    apply (Iso.eq_inv_comp (α_ _ _ _)).mpr
    exact h.symm

end ConstantConeHom

namespace ConstantConeHom
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone HigherCategory
open ConstantConeRestriction
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]
  {P Q : Cone (ConstantIndexedCone.diagram (I := I) (B := B))}

def fromArrow (a : StrictChainArrow.Arrow (restriction P) (restriction Q)) :
    IndexedConeMapping.Arrow P Q where
  obj i := a.obj i
  edge h := a.edge h
  coherence hij hjk := by
    apply Iso.ext
    have h := a.pair hjk hij
    dsimp only [IndexedConeMapping.leftPair, IndexedConeMapping.rightPair,
      ConstantIndexedCone.diagram, ConstantIndexedCone.core]
    simp only [ConstantIndexedCone.comparison_naturality,
      ConstantIndexedCone.comparison_app]
    dsimp +instances [restriction, whiskerLeftIso, whiskerRightIso] at h ⊢
    simp [Category.assoc] at h ⊢
    have h1 := (Iso.eq_inv_comp (λ_ _)).mp h
    have h2 := (Iso.eq_inv_comp (α_ _ _ _)).mp h1
    exact h2.symm

theorem to_from (a : StrictChainArrow.Arrow (restriction P) (restriction Q)) :
    toArrow (fromArrow a) = a := by cases a; rfl

theorem from_to (a : IndexedConeMapping.Arrow P Q) : fromArrow (toArrow a) = a := by
  cases a; rfl

def toCell {a b : IndexedConeMapping.Arrow P Q} (m : IndexedConeMapping.Cell a b) :
    StrictChainCell.Cell (toArrow a) (toArrow b) where
  obj i := m.obj i
  edge h := m.edge h

def fromCell {a b : IndexedConeMapping.Arrow P Q}
    (m : StrictChainCell.Cell (toArrow a) (toArrow b)) : IndexedConeMapping.Cell a b where
  obj i := m.obj i
  edge h := m.edge h

def toHom (P Q : Cone (ConstantIndexedCone.diagram (I := I) (B := B))) :
    IndexedConeMapping.Arrow P Q ⥤ StrictChainArrow.Arrow (restriction P) (restriction Q) where
  obj := toArrow
  map := toCell

instance faithful (P Q : Cone (ConstantIndexedCone.diagram (I := I) (B := B))) :
    (toHom P Q).Faithful where
  map_injective h := by
    apply IndexedConeMapping.Cell.ext
    intro i
    exact congrArg (fun m => m.obj i) h

instance full (P Q : Cone (ConstantIndexedCone.diagram (I := I) (B := B))) :
    (toHom P Q).Full where
  map_surjective m := ⟨fromCell m, by cases m; rfl⟩

instance essSurj (P Q : Cone (ConstantIndexedCone.diagram (I := I) (B := B))) :
    (toHom P Q).EssSurj where
  mem_essImage a := ⟨fromArrow a, ⟨eqToIso (to_from a)⟩⟩

instance homEquivalence (P Q : Cone (ConstantIndexedCone.diagram (I := I) (B := B))) :
    (toHom P Q).IsEquivalence where

end ConstantConeHom

end SquareKit.FiniteOverlap
