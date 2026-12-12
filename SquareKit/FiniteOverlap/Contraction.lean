import SquareKit.FiniteOverlap.ChainArrows

/-! Contraction at a terminal point and the union topology. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace ConstantCone
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
universe u v w x y
variable {C : Type u} [Category.{v} C] {B : Type w} [Bicategory.{x,y} B]

def constant (b : B) : Pseudofunctor (LocallyDiscrete C) B :=
  LocallyDiscrete.mkPseudofunctor (fun _ => b) (fun _ => 𝟙 b)
    (fun _ => Iso.refl _) (fun _ _ => (λ_ (𝟙 b)).symm)
    (by intros; dsimp; bicategory)
    (by intros; dsimp; bicategory)
    (by intros; dsimp; bicategory)

section Lift
variable {D : Type*} [Category* D] {P Q : C ⥤ D}

def liftTrans (a : P ⟶ Q) : P.toPseudofunctor ⟶ Q.toPseudofunctor where
  app x := (a.app x.as).toLoc
  naturality f := eqToIso (by
    change (P.map f.as ≫ a.app _).toLoc = (a.app _ ≫ Q.map f.as).toLoc
    exact congrArg (fun f => f.toLoc) (a.naturality f.as))
  naturality_naturality := by intros; apply Subsingleton.elim
  naturality_id := by intros; apply Subsingleton.elim
  naturality_comp := by intros; apply Subsingleton.elim
end Lift

variable (t : C) (ht : Limits.IsTerminal t)

def terminalLeg : (𝟭 C) ⟶ (Functor.const C).obj t where
  app x := ht.from x
  naturality := by intros; apply ht.hom_ext

def contraction (F : Pseudofunctor (LocallyDiscrete C) B) :
    (𝟭 C).toPseudofunctor.comp F ⟶ ((Functor.const C).obj t).toPseudofunctor.comp F :=
  SquareKit.PseudofunctorPostcomposition.postTrans F (liftTrans (terminalLeg t ht))

theorem contraction_app (F : Pseudofunctor (LocallyDiscrete C) B) (x : C) :
    (contraction t ht F).app ⟨x⟩ = F.map (ht.from x).toLoc := rfl

end ConstantCone

namespace FiniteDiscreteSite
open CategoryTheory
universe u
variable {α : Type u} [DecidableEq α]

/-- The union topology on finite subsets. A covering sieve contains an open
through every point, including the vacuous case of the empty open. -/
def topology : GrothendieckTopology (Finset α) where
  sieves U := {S | ∀ p ∈ U, ∃ (V : Finset α) (f : V ⟶ U), S f ∧ p ∈ V}
  top_mem' U p hp := ⟨U, 𝟙 U, trivial, hp⟩
  pullback_stable' {U V S} f h p hp := by
    obtain ⟨W, g, hg, hW⟩ := h p (leOfHom f hp)
    refine ⟨W ∩ V, homOfLE Finset.inter_subset_right, ?_, Finset.mem_inter.mpr ⟨hW, hp⟩⟩
    exact S.downward_closed hg (homOfLE Finset.inter_subset_left)
  transitive' {U S} h R k p hp := by
    obtain ⟨V, f, hf, hV⟩ := h p hp
    obtain ⟨W, g, hg, hW⟩ := k hf p hV
    exact ⟨W, g ≫ f, hg, hW⟩

theorem cover_iff_singletons {U : Finset α} (S : Sieve U) :
    S ∈ topology U ↔ ∀ p (hp : p ∈ U), S (homOfLE (Finset.singleton_subset_iff.mpr hp)) := by
  constructor
  · intro h p hp
    obtain ⟨V, f, hf, hV⟩ := h p hp
    exact S.downward_closed hf (homOfLE (Finset.singleton_subset_iff.mpr hV))
  · intro h p hp
    exact ⟨{p}, homOfLE (Finset.singleton_subset_iff.mpr hp), h p hp, Finset.mem_singleton_self p⟩

theorem two_point_recovery : topology (α := Bool) = SquareKit.TwoPointOpenSite.topology := rfl
theorem empty_cover (S : Sieve (∅ : Finset α)) : S ∈ topology ∅ := by
  intro p hp
  exact False.elim (Finset.notMem_empty p hp)

end FiniteDiscreteSite
namespace SieveAtomIndex
open CategoryTheory
variable {α : Type} [DecidableEq α] {U : Finset α} (S : Sieve U) (p : α)

abbrev Members := ObjectProperty.FullSubcategory (fun V : S.arrows.category => p ∈ V.obj.left)

def atom (hS : S ∈ FiniteDiscreteSite.topology U) (hp : p ∈ U) : Members S p :=
  ⟨S.arrows.categoryMk (homOfLE (Finset.singleton_subset_iff.mpr hp))
    ((FiniteDiscreteSite.cover_iff_singletons S).mp hS p hp), Finset.mem_singleton_self p⟩

def atomInitial (hS : S ∈ FiniteDiscreteSite.topology U) (hp : p ∈ U) :
    Limits.IsInitial (atom S p hS hp) :=
  Limits.IsInitial.ofUniqueHom
    (fun V => ObjectProperty.homMk (ObjectProperty.homMk
      (Over.homMk (homOfLE (Finset.singleton_subset_iff.mpr V.property)))))
    (by intros; ext; apply Subsingleton.elim)

def atomTerminal (hS : S ∈ FiniteDiscreteSite.topology U) (hp : p ∈ U) :
    Limits.IsTerminal (Opposite.op (atom S p hS hp)) := (atomInitial S p hS hp).op
end SieveAtomIndex
namespace TerminalContraction
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B]
  (t : C) (ht : Limits.IsTerminal t) (F : Pseudofunctor (LocallyDiscrete C) B)

def equivalence
    (e : ∀ x : C, Bicategory.Equivalence (F.obj ⟨x⟩) (F.obj ⟨t⟩))
    (he : ∀ x, F.map (ht.from x).toLoc = (e x).hom) :
    Bicategory.Equivalence ((𝟭 C).toPseudofunctor.comp F)
      (((Functor.const C).obj t).toPseudofunctor.comp F) :=
  PointwiseInverse.equivalence (ConstantCone.contraction t ht F)
    (fun x => e x.as) (funext (fun x => he x.as))

theorem equivalence_hom
    (e : ∀ x : C, Bicategory.Equivalence (F.obj ⟨x⟩) (F.obj ⟨t⟩))
    (he : ∀ x, F.map (ht.from x).toLoc = (e x).hom) :
    (equivalence t ht F e he).hom = ConstantCone.contraction t ht F := rfl
end TerminalContraction

namespace ConstantCoherence
open CategoryTheory Bicategory ConstantCone
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B]
  (t : C) (F : Pseudofunctor (LocallyDiscrete C) B)

theorem constant_mapComp {x y z : LocallyDiscrete C} (f : x ⟶ y) (g : y ⟶ z) :
    (((Functor.const C).obj t).toPseudofunctor.comp F).mapComp f g =
      (λ_ (F.map (𝟙 (LocallyDiscrete.mk t)))).symm ≪≫
        (whiskerRightIso (F.mapId (LocallyDiscrete.mk t)) (F.map (𝟙 (LocallyDiscrete.mk t)))).symm := by
  rcases x with ⟨x⟩
  rcases y with ⟨y⟩
  rcases z with ⟨z⟩
  rcases f with ⟨f⟩
  rcases g with ⟨g⟩
  change F.map₂Iso (λ_ (𝟙 (LocallyDiscrete.mk t))).symm ≪≫
    F.mapComp (𝟙 (LocallyDiscrete.mk t)) (𝟙 (LocallyDiscrete.mk t)) = _
  rw [F.mapComp_id_left]
  simp
theorem constant_mapId (x : LocallyDiscrete C) :
    (((Functor.const C).obj t).toPseudofunctor.comp F).mapId x = F.mapId (LocallyDiscrete.mk t) := by
  rcases x with ⟨x⟩
  apply Iso.ext
  change F.map₂ (𝟙 (𝟙 (LocallyDiscrete.mk t))) ≫ (F.mapId (LocallyDiscrete.mk t)).hom = _
  simp

theorem identity_index : (𝟭 C).toPseudofunctor = Pseudofunctor.id (LocallyDiscrete C) := by
  dsimp [Functor.toPseudofunctor, pseudofunctorOfIsLocallyDiscrete, Pseudofunctor.id]
  congr 1
  dsimp [PrelaxFunctor.id, PrelaxFunctorStruct.id, Prefunctor.id]
  congr 1
  simp only
  congr 1
  funext x y f g η
  apply Subsingleton.elim
end ConstantCoherence

namespace ConstantNormalization
open CategoryTheory Bicategory ConstantCone
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B]
  (t : C) (F : Pseudofunctor (LocallyDiscrete C) B)

theorem identity_source : (𝟭 C).toPseudofunctor.comp F = F := by
  rw [ConstantCoherence.identity_index, SquareKit.PseudofunctorComposition.id_comp]

theorem unitNormalization_comp {b : B} {j : b ⟶ b} (q : j ≅ 𝟙 b) :
    ((ρ_ j) ≪≫ q ≪≫ (λ_ (𝟙 b)).symm).hom ≫ 𝟙 b ◁ (λ_ (𝟙 b)).inv =
      ((λ_ j).symm ≪≫ (whiskerRightIso q j).symm).hom ▷ 𝟙 b ≫
      (α_ j j (𝟙 b)).hom ≫ j ◁ ((ρ_ j) ≪≫ q ≪≫ (λ_ (𝟙 b)).symm).hom ≫
      (α_ j (𝟙 b) (𝟙 b)).inv ≫ ((ρ_ j) ≪≫ q ≪≫ (λ_ (𝟙 b)).symm).hom ▷ 𝟙 b ≫
      (α_ (𝟙 b) (𝟙 b) (𝟙 b)).hom := by
  symm
  calc
    _ = 𝟙 _ ⊗≫ (q.inv ▷ j ≫ j ◁ q.hom) ⊗≫ q.hom ⊗≫ 𝟙 _ := by
      dsimp
      bicategory
    _ = 𝟙 _ ⊗≫ (𝟙 b ◁ q.hom ≫ q.inv ▷ 𝟙 b) ⊗≫ q.hom ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
    _ = _ := by
      dsimp
      bicategory
      simp
      bicategory

def comparison : ((Functor.const C).obj t).toPseudofunctor.comp F ⟶ constant (C := C) (F.obj ⟨t⟩) where
  app _ := 𝟙 (F.obj ⟨t⟩)
  naturality := by
    rintro ⟨x⟩ ⟨y⟩ ⟨f⟩
    exact (ρ_ (F.map (𝟙 (LocallyDiscrete.mk t)))) ≪≫ F.mapId (LocallyDiscrete.mk t) ≪≫ (λ_ (𝟙 (F.obj ⟨t⟩))).symm
  naturality_naturality := by
    intro x y f g η
    obtain rfl := obj_ext_of_isDiscrete η
    have hη : η = 𝟙 f := Subsingleton.elim _ _
    subst η
    simp
  naturality_id := by
    rintro ⟨x⟩
    rw [ConstantCoherence.constant_mapId]
    dsimp +instances [constant, CategoryStruct.id]
    bicategory
  naturality_comp := by
    rintro ⟨x⟩ ⟨y⟩ ⟨z⟩ ⟨f⟩ ⟨g⟩
    rw [ConstantCoherence.constant_mapComp]
    dsimp +instances [constant, CategoryStruct.id, CategoryStruct.comp]
    exact unitNormalization_comp (F.mapId (LocallyDiscrete.mk t))
end ConstantNormalization

namespace NormalizedContraction
open CategoryTheory Bicategory ConstantCone SquareKit
open scoped Pseudofunctor.StrongTrans
variable {C : Type} [Category.{0} C] {B : Type} [Bicategory.{0,0} B]
  (t : C) (ht : Limits.IsTerminal t) (F : Pseudofunctor (LocallyDiscrete C) B)

def normalization : Bicategory.Equivalence
    (((Functor.const C).obj t).toPseudofunctor.comp F) (constant (C := C) (F.obj ⟨t⟩)) :=
  PointwiseInverse.equivalence (ConstantNormalization.comparison t F)
    (fun _ => Bicategory.Equivalence.id (F.obj ⟨t⟩)) rfl

def equivalence
    (e : ∀ x : C, Bicategory.Equivalence (F.obj ⟨x⟩) (F.obj ⟨t⟩))
    (he : ∀ x, F.map (ht.from x).toLoc = (e x).hom) :
    Bicategory.Equivalence F (constant (C := C) (F.obj ⟨t⟩)) :=
  Biequivalence.equivalenceComp
    (FiniteHigherCompletion.equalityEquivalence (ConstantNormalization.identity_source F).symm)
    (Biequivalence.equivalenceComp (TerminalContraction.equivalence t ht F e he)
      (normalization t F))

def fromEquivalenceArrows
    (hF : ∀ {x y : LocallyDiscrete C} (f : x ⟶ y), HigherCategory.IsEquivalenceArrow (F.map f)) :
    Bicategory.Equivalence F (constant (C := C) (F.obj ⟨t⟩)) :=
  equivalence t ht F (fun x => (hF (ht.from x).toLoc).choose)
    (fun x => (hF (ht.from x).toLoc).choose_spec.symm)

end NormalizedContraction

end SquareKit.FiniteOverlap
