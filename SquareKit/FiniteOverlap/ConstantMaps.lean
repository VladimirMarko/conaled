import SquareKit.FiniteOverlap.Contraction

/-! Constant diagrams and evaluation on hom categories. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace ConstantMapping
open CategoryTheory Bicategory ConstantCone
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B]

def constantTrans {b c : B} (f : b ⟶ c) : constant (C := C) b ⟶ constant c where
  app _ := f
  naturality _ := (λ_ f) ≪≫ (ρ_ f).symm
  naturality_naturality := by
    intro x y u v η
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 u := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by intros; dsimp +instances [constant]; bicategory
  naturality_comp := by intros; dsimp +instances [constant]; bicategory

def constantMod {b c : B} {f g : b ⟶ c} (m : f ⟶ g) :
    constantTrans (C := C) f ⟶ constantTrans g where
  as.app _ := m
  as.naturality := by intros; dsimp +instances [constantTrans, constant]; bicategory

def constantMapId (b : B) : constantTrans (C := C) (𝟙 b) ≅ 𝟙 (constant b) :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intros; dsimp +instances [constantTrans, constant]; bicategory)

def constantMapComp {b c d : B} (f : b ⟶ c) (g : c ⟶ d) :
    constantTrans (C := C) (f ≫ g) ≅ constantTrans f ≫ constantTrans g :=
  Pseudofunctor.StrongTrans.isoMk (fun _ => Iso.refl _) (by
    intros; dsimp +instances [constantTrans, constant]; bicategory)

def constantFunctor : Pseudofunctor B (Pseudofunctor (LocallyDiscrete C) B) where
  obj := constant
  map := constantTrans
  map₂ := constantMod
  mapId := constantMapId
  mapComp := constantMapComp
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; ext; dsimp +instances [constantMod, constantMapComp, constantTrans]; simp
  map₂_whisker_right := by intros; ext; dsimp +instances [constantMod, constantMapComp, constantTrans]; simp
  map₂_associator := by intros; ext; dsimp +instances [constantMod, constantMapComp, constantTrans]; simp
  map₂_left_unitor := by intros; ext; dsimp +instances [constantMod, constantMapComp, constantMapId, constantTrans]; simp
  map₂_right_unitor := by intros; ext; dsimp +instances [constantMod, constantMapComp, constantMapId, constantTrans]; simp

end ConstantMapping

namespace ConstantMapping
open CategoryTheory Bicategory ConstantCone
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B]

def evaluation (x : C) : Pseudofunctor (Pseudofunctor (LocallyDiscrete C) B) B where
  obj F := F.obj ⟨x⟩
  map a := a.app ⟨x⟩
  map₂ m := m.as.app ⟨x⟩
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_id := by intros; rfl
  map₂_comp := by intros; rfl
  map₂_whisker_left := by intros; simp
  map₂_whisker_right := by intros; simp
  map₂_associator := by intros; simp
  map₂_left_unitor := by intros; simp
  map₂_right_unitor := by intros; simp

theorem constant_evaluation (x : C) :
    (constantFunctor (C := C) (B := B)).comp (evaluation x) = Pseudofunctor.id B := by
  dsimp only [constantFunctor, evaluation, Pseudofunctor.comp, Pseudofunctor.id]
  congr 1
  · funext b
    apply Iso.ext
    simp [constantMapId, constantTrans]
  · funext b c d f g
    apply Iso.ext
    simp [constantMapComp, constantTrans]
end ConstantMapping

namespace ConstantHom
open CategoryTheory Bicategory ConstantCone ConstantMapping
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B]
  {b c : B} (a : constant (C := C) b ⟶ constant c)

def along {x y : C} (f : x ⟶ y) : a.app ⟨x⟩ ≅ a.app ⟨y⟩ :=
  (ρ_ (a.app ⟨x⟩)).symm ≪≫ (a.naturality f.toLoc).symm ≪≫ (λ_ (a.app ⟨y⟩))

theorem along_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    along a (x := x) (y := z) (f ≫ g) =
      along a (x := x) (y := y) f ≪≫ along a (x := y) (y := z) g := by
  unfold along
  change (ρ_ (a.app ⟨x⟩)).symm ≪≫ (a.naturality (f.toLoc ≫ g.toLoc)).symm ≪≫ _ = _
  rw [a.naturality_comp_iso]
  apply Iso.ext
  dsimp +instances [constant]
  bicategory

def comparison (t : C) (ht : Limits.IsTerminal t) :
    a ≅ constantTrans (a.app ⟨t⟩) :=
  Pseudofunctor.StrongTrans.isoMk (fun x => along a (ht.from x.as)) (by
    rintro ⟨x⟩ ⟨y⟩ ⟨f⟩
    have hc := along_comp a f (ht.from y)
    have he : f ≫ ht.from y = ht.from x := ht.hom_ext _ _
    rw [he] at hc
    rw [hc]
    dsimp +instances [constantTrans, constant, along]
    bicategory
    simp [Quiver.Hom.toLoc, Category.assoc])
end ConstantHom

namespace ConstantHom
open CategoryTheory Bicategory ConstantCone ConstantMapping
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B]
  {b c : B} {a a' : constant (C := C) b ⟶ constant c}

theorem along_naturality (m : a ⟶ a') {x y : C} (f : x ⟶ y) :
    m.as.app ⟨x⟩ ≫ (along a' f).hom = (along a f).hom ≫ m.as.app ⟨y⟩ := by
  have hm := m.as.naturality f.toLoc
  apply (cancel_epi ((a.naturality f.toLoc).hom ≫ (ρ_ (a.app ⟨x⟩)).hom)).mp
  calc
    _ = ((a.naturality f.toLoc).hom ≫ m.as.app ⟨x⟩ ▷ 𝟙 c) ≫
        (a'.naturality f.toLoc).inv ≫ (λ_ (a'.app ⟨y⟩)).hom := by
      dsimp [along]
      bicategory
    _ = (𝟙 b ◁ m.as.app ⟨y⟩ ≫ (a'.naturality f.toLoc).hom) ≫
        (a'.naturality f.toLoc).inv ≫ (λ_ (a'.app ⟨y⟩)).hom := by
      exact congrArg (fun z => z ≫ (a'.naturality f.toLoc).inv ≫ (λ_ (a'.app ⟨y⟩)).hom) hm.symm
    _ = _ := by
      dsimp [along]
      simp [Category.assoc]
end ConstantHom

namespace ConstantHom
open CategoryTheory Bicategory ConstantCone ConstantMapping
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B] {b c : B}

theorem along_id (a : constant (C := C) b ⟶ constant c) (x : C) :
    along a (𝟙 x) = Iso.refl (a.app ⟨x⟩) := by
  unfold along
  rw [Quiver.Hom.id_toLoc, a.naturality_id_iso]
  apply Iso.ext
  dsimp +instances [constant]
  bicategory

def evaluationHom (t : C) : (constant (C := C) b ⟶ constant c) ⥤ (b ⟶ c) where
  obj a := a.app ⟨t⟩
  map m := m.as.app ⟨t⟩

def constantHom : (b ⟶ c) ⥤ (constant (C := C) b ⟶ constant c) where
  obj := constantTrans
  map := constantMod

def homUnit (t : C) (ht : Limits.IsTerminal t) :
    𝟭 (constant (C := C) b ⟶ constant c) ≅ evaluationHom t ⋙ constantHom :=
  NatIso.ofComponents (fun a => comparison a t ht) (by
    intro a a' m
    ext x
    exact along_naturality m (ht.from x.as))

def homCounit (t : C) : constantHom ⋙ evaluationHom (B := B) (b := b) (c := c) t ≅ 𝟭 (b ⟶ c) :=
  NatIso.ofComponents (fun _ => Iso.refl _)

def homEquivalence (t : C) (ht : Limits.IsTerminal t) :
    (constant (C := C) b ⟶ constant c) ≌ (b ⟶ c) where
  functor := evaluationHom t
  inverse := constantHom
  unitIso := homUnit t ht
  counitIso := homCounit t
  functor_unitIso_comp := by
    intro a
    change (along a (ht.from t)).hom ≫ 𝟙 (a.app ⟨t⟩) = 𝟙 _
    rw [show ht.from t = 𝟙 t from ht.hom_ext _ _, along_id]
    simp

end ConstantHom

namespace HomTransport
open CategoryTheory Bicategory SquareKit SquareKit.HigherCategory
variable {A B C : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B] [Bicategory.{0,0} C]
  (F : Pseudofunctor A B) {a b a' b' : A}
  (e : Bicategory.Equivalence a a') (d : Bicategory.Equivalence b b')

def conjugate : (a ⟶ b) ⥤ (a' ⟶ b') :=
  HomWhiskering.left e.inv b ⋙ HomWhiskering.right a' d.hom

def mapConjugate : conjugate e d ⋙ F.toPrelaxFunctor.mapFunctor a' b' ≅
    F.toPrelaxFunctor.mapFunctor a b ⋙
      conjugate (Biequivalence.mapEquivalence F e) (Biequivalence.mapEquivalence F d) :=
  NatIso.ofComponents (fun f => F.mapComp (e.inv ≫ f) d.hom ≪≫
    whiskerRightIso (F.mapComp e.inv f) (F.map d.hom)) (by
      intro f g m
      dsimp [conjugate, HomWhiskering.left, HomWhiskering.right, Biequivalence.mapEquivalence]
      rw [F.map₂_whisker_right, F.map₂_whisker_left]
      simp only [comp_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]
      simp only [← comp_whiskerRight, Iso.inv_hom_id, Category.comp_id])

instance conjugate_isEquivalence : (conjugate e d).IsEquivalence := by
  let : (HomWhiskering.left e.inv b).IsEquivalence :=
    (HomWhiskering.leftEquivalence (Biequivalence.equivalenceSymm e) b).isEquivalence_functor
  let : (HomWhiskering.right a' d.hom).IsEquivalence := HomWhiskering.right_isEquivalence a' d
  unfold conjugate
  infer_instance

include e d in
theorem local_equivalence
    (h : (F.toPrelaxFunctor.mapFunctor a' b').IsEquivalence) :
    (F.toPrelaxFunctor.mapFunctor a b).IsEquivalence := by
  let := h
  let : (conjugate e d ⋙ F.toPrelaxFunctor.mapFunctor a' b').IsEquivalence := inferInstance
  let : (F.toPrelaxFunctor.mapFunctor a b ⋙
      conjugate (Biequivalence.mapEquivalence F e) (Biequivalence.mapEquivalence F d)).IsEquivalence :=
    Functor.isEquivalence_of_iso (mapConjugate F e d)
  exact Functor.isEquivalence_of_comp_right (F.toPrelaxFunctor.mapFunctor a b)
    (conjugate (Biequivalence.mapEquivalence F e) (Biequivalence.mapEquivalence F d))

theorem of_comp_left (F : Pseudofunctor A B) (G : Pseudofunctor B C)
    (hF : IsBiequivalence F) (hFG : IsBiequivalence (F.comp G)) : IsBiequivalence G := by
  constructor
  · intro c
    obtain ⟨a, e⟩ := hFG.1 c
    exact ⟨F.obj a, e⟩
  · intro b b'
    obtain ⟨a, ⟨e⟩⟩ := hF.1 b
    obtain ⟨a', ⟨d⟩⟩ := hF.1 b'
    apply local_equivalence G (Biequivalence.equivalenceSymm e) (Biequivalence.equivalenceSymm d)
    let := hF.2 a a'
    let : (F.toPrelaxFunctor.mapFunctor a a' ⋙
        G.toPrelaxFunctor.mapFunctor (F.obj a) (F.obj a')).IsEquivalence := hFG.2 a a'
    exact Functor.isEquivalence_of_comp_left (F.toPrelaxFunctor.mapFunctor a a')
      (G.toPrelaxFunctor.mapFunctor (F.obj a) (F.obj a'))
end HomTransport

end SquareKit.FiniteOverlap
