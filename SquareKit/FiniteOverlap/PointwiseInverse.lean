import SquareKit.FiniteOverlap.Diagrams

/-! From pointwise adjoint equivalences to equivalences of pseudofunctors. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace EquivalenceMate
open CategoryTheory Bicategory SquareKit.FiniteHigherCell
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d : B} (e : Bicategory.Equivalence a b) (f : Bicategory.Equivalence c d)
  {g : a ⟶ c} {h : b ⟶ d}

def mateIso (q : g ≫ f.hom ≅ e.hom ≫ h) : e.inv ≫ g ≅ h ≫ f.inv := by
  letI : IsIso (mateEquiv e.adj f.adj q.hom) := by
    rw [mateEquiv_apply']
    dsimp [bicategoricalComp]
    infer_instance
  exact asIso (mateEquiv e.adj f.adj q.hom)

variable {a₀ a₁ a₂ b₀ b₁ b₂ : B}
  (e₀ : Bicategory.Equivalence a₀ b₀) (e₁ : Bicategory.Equivalence a₁ b₁)
  (e₂ : Bicategory.Equivalence a₂ b₂)
  {g₁ : a₀ ⟶ a₁} {g₂ : a₁ ⟶ a₂} {h₁ : b₀ ⟶ b₁} {h₂ : b₁ ⟶ b₂}

theorem mateIso_paste (q : g₁ ≫ e₁.hom ≅ e₀.hom ≫ h₁)
    (r : g₂ ≫ e₂.hom ≅ e₁.hom ≫ h₂) :
    mateIso e₀ e₂ (pasteSquare q r) =
      (pasteSquare (mateIso e₀ e₁ q).symm (mateIso e₁ e₂ r).symm).symm := by
  apply Iso.ext
  simpa [mateIso, pasteSquare, leftAdjointSquare.vcomp, rightAdjointSquare.vcomp, Category.assoc]
    using mateEquiv_vcomp e₀.adj e₁.adj e₂.adj q.hom r.hom

section Naturality
variable {a b c d : B} (e : Bicategory.Equivalence a b) (f : Bicategory.Equivalence c d)
  {g g' : a ⟶ c} {h h' : b ⟶ d}
theorem mate_pre_post (q : g ≫ f.hom ⟶ e.hom ≫ h) (u : g' ⟶ g) (v : h ⟶ h') :
    mateEquiv e.adj f.adj (u ▷ f.hom ≫ q ≫ e.hom ◁ v) =
      e.inv ◁ u ≫ mateEquiv e.adj f.adj q ≫ v ▷ f.inv := by
  calc
    _ = 𝟙 _ ⊗≫ e.inv ◁ (g' ◁ f.unit.hom ≫ u ▷ (f.hom ≫ f.inv)) ⊗≫
        e.inv ◁ q ▷ f.inv ⊗≫
        (((e.inv ≫ e.hom) ◁ v ≫ e.counit.hom ▷ h') ▷ f.inv) ⊗≫ 𝟙 _ := by
      simp only [mateEquiv_apply', whiskerLeft_comp, comp_whiskerRight]
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ◁ (u ▷ 𝟙 c ≫ g ◁ f.unit.hom) ⊗≫
        e.inv ◁ q ▷ f.inv ⊗≫
        ((e.counit.hom ▷ h ≫ 𝟙 b ◁ v) ▷ f.inv) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange, ← whisker_exchange]
    _ = _ := by
      simp only [mateEquiv_apply', whiskerLeft_comp, comp_whiskerRight]
      bicategory

theorem mateIso_adjust (q : g ≫ f.hom ≅ e.hom ≫ h) (u : g' ≅ g) (v : h ≅ h') :
    mateIso e f (whiskerRightIso u f.hom ≪≫ q ≪≫ whiskerLeftIso e.hom v) =
      whiskerLeftIso e.inv u ≪≫ mateIso e f q ≪≫ whiskerRightIso v f.inv := by
  apply Iso.ext
  simpa [mateIso, Category.assoc] using mate_pre_post e f q.hom u.hom v.hom

theorem mateIso_unit : mateIso e e ((λ_ e.hom) ≪≫ (ρ_ e.hom).symm) =
    (ρ_ e.inv) ≪≫ (λ_ e.inv).symm := by
  apply Iso.ext
  exact mateEquiv_leftUnitor_hom_rightUnitor_inv e.adj

theorem inverseMate_naturality (q : g ≫ f.hom ≅ e.hom ≫ h)
    (q' : g' ≫ f.hom ≅ e.hom ≫ h') (u : g ⟶ g') (v : h ⟶ h')
    (w : u ▷ f.hom ≫ q'.hom = q.hom ≫ e.hom ◁ v) :
    v ▷ f.inv ≫ (mateIso e f q').inv = (mateIso e f q).inv ≫ e.inv ◁ u := by
  have hw := congrArg (mateEquiv e.adj f.adj) w
  have hl := mate_pre_post e f q'.hom u (𝟙 h')
  have hr := mate_pre_post e f q.hom (𝟙 g) v
  simp only [whiskerLeft_id, id_whiskerRight, Category.comp_id, Category.id_comp] at hl hr
  rw [hl, hr] at hw
  apply (cancel_epi (mateIso e f q).hom).mp
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  change (mateEquiv e.adj f.adj q.hom ≫ v ▷ f.inv) ≫ (mateIso e f q').inv = _
  rw [← hw]
  simp [mateIso, Category.assoc]
end Naturality
end EquivalenceMate

namespace PointwiseInverse
open CategoryTheory Bicategory SquareKit.FiniteHigherCell EquivalenceMate
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {F G : Pseudofunctor A B}

def inverse (a : F ⟶ G) (e : ∀ x, Bicategory.Equivalence (F.obj x) (G.obj x))
    (he : a.app = fun x => (e x).hom) : G ⟶ F := by
  rcases a with ⟨app, nat, nn, ni, nc⟩
  dsimp only at he
  subst app
  let a : F ⟶ G := {
    app := fun x => (e x).hom
    naturality := nat
    naturality_naturality := nn
    naturality_id := ni
    naturality_comp := nc }
  refine {
    app := fun x => (e x).inv
    naturality := fun {x y} f => (mateIso (e x) (e y) (nat f)).symm
    naturality_naturality := ?_
    naturality_id := ?_
    naturality_comp := ?_ }
  · intro x y f g t
    exact inverseMate_naturality (e x) (e y) (nat f) (nat g) (F.map₂ t) (G.map₂ t) (nn t)
  · intro x
    have hi : nat (𝟙 x) = whiskerRightIso (F.mapId x) (e x).hom ≪≫
        ((λ_ (e x).hom) ≪≫ (ρ_ (e x).hom).symm) ≪≫ whiskerLeftIso (e x).hom (G.mapId x).symm := by
      simpa only [Iso.trans_assoc] using a.naturality_id_iso x
    dsimp only [Iso.symm_hom]
    rw [hi, mateIso_adjust, mateIso_unit]
    simp [Category.assoc]
  · intro x y z f g
    have hc : nat (f ≫ g) = whiskerRightIso (F.mapComp f g) (e z).hom ≪≫
        pasteSquare (nat f) (nat g) ≪≫ whiskerLeftIso (e x).hom (G.mapComp f g).symm := by
      simpa only [pasteSquare, Iso.trans_assoc] using a.naturality_comp_iso f g
    dsimp only [Iso.symm_hom]
    rw [hc, mateIso_adjust, mateIso_paste]
    simp [pasteSquare, Category.assoc]
end PointwiseInverse

namespace PointwiseUnit
open CategoryTheory Bicategory SquareKit.FiniteHigherCell EquivalenceMate
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d : B} (e : Bicategory.Equivalence a b) (f : Bicategory.Equivalence c d)
  {g : a ⟶ c} {h : b ⟶ d}

theorem unit_square (q : g ≫ f.hom ≅ e.hom ≫ h) :
    g ◁ f.unit.hom ≫ (stackSquare q (mateIso e f q).symm).hom =
      (ρ_ g).hom ≫ (λ_ g).inv ≫ e.unit.hom ▷ g := by
  let _ : IsIso (mateEquiv e.adj f.adj q.hom) := by
    change IsIso (mateIso e f q).hom
    infer_instance
  have hm := (mateEquiv_eq_iff e.adj f.adj q.hom (mateEquiv e.adj f.adj q.hom)).mp rfl
  have hw := congrArg (fun z => (ρ_ g).hom ≫ z ≫
    (e.hom ◁ (mateIso e f q).inv ≫ (α_ e.hom e.inv g).inv)) hm.symm
  simpa [Adjunction.homEquiv₁_symm_apply, Adjunction.homEquiv₂_apply,
    mateIso, stackSquare, Category.assoc, ← whiskerLeft_comp_assoc] using hw
end PointwiseUnit

namespace PointwiseInverse
open CategoryTheory Bicategory SquareKit.FiniteHigherCell EquivalenceMate PointwiseUnit
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {F G : Pseudofunctor A B}

def unitIso (a : F ⟶ G) (e : ∀ x, Bicategory.Equivalence (F.obj x) (G.obj x))
    (he : a.app = fun x => (e x).hom) : 𝟙 F ≅ a ≫ inverse a e he := by
  rcases a with ⟨app, nat, nn, ni, nc⟩
  dsimp only at he
  subst app
  refine Pseudofunctor.StrongTrans.isoMk (fun x => (e x).unit) ?_
  intro x y f
  dsimp +instances [inverse]
  conv_rhs =>
    rw [Category.assoc]
  simpa [stackSquare, Category.assoc] using unit_square (e x) (e y) (nat f)
end PointwiseInverse

namespace PointwiseCounit
open CategoryTheory Bicategory SquareKit.FiniteHigherCell EquivalenceMate
variable {B : Type} [Bicategory.{0,0} B]
  {a b c d : B} (e : Bicategory.Equivalence a b) (f : Bicategory.Equivalence c d)
  {g : a ⟶ c} {h : b ⟶ d}

theorem mate_alt (q : g ≫ f.hom ⟶ e.hom ≫ h) :
    mateEquiv e.adj f.adj q =
      f.adj.homEquiv₂ ((α_ e.inv g f.hom).hom ≫ e.adj.homEquiv₁ q) := by
  simp only [mateEquiv_apply', Adjunction.homEquiv₂_apply, Adjunction.homEquiv₁_apply]
  bicategory

theorem counit_mate (q : g ≫ f.hom ≅ e.hom ≫ h) :
    (mateIso e f q).hom ▷ f.hom ≫ (α_ h f.inv f.hom).hom ≫
      h ◁ f.counit.hom ≫ (ρ_ h).hom =
    (α_ e.inv g f.hom).hom ≫ e.inv ◁ q.hom ≫
      (α_ e.inv e.hom h).inv ≫ e.counit.hom ▷ h ≫ (λ_ h).hom := by
  have hm := congrArg f.adj.homEquiv₂.symm (mate_alt e f q.hom)
  simpa [mateIso, Adjunction.homEquiv₂_symm_apply, Adjunction.homEquiv₁_apply,
    Category.assoc] using hm
theorem counit_square (q : g ≫ f.hom ≅ e.hom ≫ h) :
    h ◁ f.counit.hom ≫ (ρ_ h).hom ≫ (λ_ h).inv =
      (stackSquare (mateIso e f q).symm q).hom ≫ e.counit.hom ▷ h := by
  have hm := congrArg (fun z =>
    (α_ h f.inv f.hom).inv ≫ (mateIso e f q).inv ▷ f.hom ≫ z ≫ (λ_ h).inv)
    (counit_mate e f q)
  simpa [stackSquare, Category.assoc, ← comp_whiskerRight_assoc] using hm
end PointwiseCounit

namespace PointwiseInverse
open CategoryTheory Bicategory SquareKit.FiniteHigherCell EquivalenceMate PointwiseCounit
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {F G : Pseudofunctor A B}

def counitIso (a : F ⟶ G) (e : ∀ x, Bicategory.Equivalence (F.obj x) (G.obj x))
    (he : a.app = fun x => (e x).hom) : inverse a e he ≫ a ≅ 𝟙 G := by
  rcases a with ⟨app, nat, nn, ni, nc⟩
  dsimp only at he
  subst app
  refine Pseudofunctor.StrongTrans.isoMk (fun x => (e x).counit) ?_
  intro x y f
  dsimp +instances [inverse]
  simpa [stackSquare, Category.assoc] using counit_square (e x) (e y) (nat f)
end PointwiseInverse

namespace PointwiseInverse
open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]
  {F G : Pseudofunctor A B}

def equivalence (a : F ⟶ G) (e : ∀ x, Bicategory.Equivalence (F.obj x) (G.obj x))
    (he : a.app = fun x => (e x).hom) : Bicategory.Equivalence F G :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (unitIso a e he) (counitIso a e he)

theorem equivalence_hom (a : F ⟶ G) (e : ∀ x, Bicategory.Equivalence (F.obj x) (G.obj x))
    (he : a.app = fun x => (e x).hom) : (equivalence a e he).hom = a := rfl

end PointwiseInverse
namespace ConstantIndexedCone
open CategoryTheory Bicategory SquareKit IndexedDiagram IndexedCone
open scoped Pseudofunctor.StrongTrans
variable {I B : Type} [PartialOrder I] [Bicategory.{0,0} B]

theorem eqToHom_retarget {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
    {F G : Pseudofunctor X Y} (h : F = G)
    (hp : F.toPrelaxFunctor = G.toPrelaxFunctor) :
    eqToHom h = PseudofunctorCoherence.retarget (𝟙 F) h hp := by
  cases h
  rfl

def comparison : Bicategory.Equivalence ((Pseudofunctor.id B).comp (Pseudofunctor.id B)) (Pseudofunctor.id B) :=
  PointwiseInverse.equivalence
    (PseudofunctorCoherence.retarget (𝟙 ((Pseudofunctor.id B).comp (Pseudofunctor.id B)))
      (PseudofunctorComposition.id_comp _) rfl)
    (fun x => Bicategory.Equivalence.id x) rfl

theorem comparison_app (x : B) : (comparison (B := B)).hom.app x = 𝟙 x := rfl

theorem comparison_naturality {x y : B} (f : x ⟶ y) :
    (comparison (B := B)).hom.naturality f = (ρ_ f) ≪≫ (λ_ f).symm := rfl

def rebase {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
    {F G F' G' : Pseudofunctor X Y} (a : F ⟶ G)
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor) : F' ⟶ G' := by
  cases F; cases G; cases F'; cases G'; cases pF; cases pG
  refine {
    app := a.app
    naturality := a.naturality
    naturality_naturality := a.naturality_naturality
    naturality_id := ?_
    naturality_comp := ?_ }
  · cases eF; cases eG; exact a.naturality_id
  · cases eF; cases eG; exact a.naturality_comp

def prependEqIso {X Y : Type} [Bicategory.{0,0} X] [Bicategory.{0,0} Y]
    {F G H : Pseudofunctor X Y} (h : F = G)
    (hp : F.toPrelaxFunctor = G.toPrelaxFunctor) (a : G ⟶ H) :
    eqToHom h ≫ a ≅ rebase a h.symm rfl hp.symm rfl := by
  cases F; cases G; cases hp
  refine Pseudofunctor.StrongTrans.isoMk (fun x =>
    eqToIso (show (eqToHom h ≫ a).app x = 𝟙 _ ≫ a.app x by
      change (eqToHom h).app x ≫ a.app x = _
      rw [FiniteHigherCell.eqToHom_app]
      rfl) ≪≫ (λ_ (a.app x))) ?_
  intro x y f
  cases h
  simp [rebase]

def normalizedLeft :=
  rebase (PseudofunctorMapping.preTrans (Pseudofunctor.id B) comparison.hom ≫ comparison.hom)
    (PseudofunctorComposition.comp_assoc _ _ _).symm rfl rfl rfl

def normalizedAssociation : normalizedLeft (B := B) ≅
    TripleComponent.right (Pseudofunctor.id B) (Pseudofunctor.id B) (Pseudofunctor.id B)
      (Pseudofunctor.id B) (Pseudofunctor.id B) comparison.hom comparison.hom :=
  Pseudofunctor.StrongTrans.isoMk (fun x => Iso.refl (𝟙 x ≫ 𝟙 x)) (by
    intro x y f
    dsimp +instances [normalizedLeft, rebase, TripleComponent.right,
      PseudofunctorMapping.preTrans, PseudofunctorPostcomposition.postTrans]
    simp only [comparison_naturality, comparison_app]
    dsimp +instances
    bicategory)

def association :
    TripleComponent.left (Pseudofunctor.id B) (Pseudofunctor.id B) (Pseudofunctor.id B)
      (Pseudofunctor.id B) (Pseudofunctor.id B) comparison.hom comparison.hom ≅
    TripleComponent.right (Pseudofunctor.id B) (Pseudofunctor.id B) (Pseudofunctor.id B)
      (Pseudofunctor.id B) (Pseudofunctor.id B) comparison.hom comparison.hom :=
  prependEqIso (PseudofunctorComposition.comp_assoc _ _ _) rfl
    (PseudofunctorMapping.preTrans (Pseudofunctor.id B) comparison.hom ≫ comparison.hom) ≪≫
    normalizedAssociation

def core : IndexedDiagram.Core I where
  fiber _ := B
  restriction _ := Pseudofunctor.id B
  comparison _ _ := comparison
  associativity _ _ _ := association

theorem component_identity {i j k l : I} (h : i < j) (k' : j < k) (l' : k < l) (x : B) :
    TripleComponent.component _ _ _ _ _ _ _ _ _ _
      ((core (B := B)).associativity h k' l') x = Iso.refl (𝟙 x ≫ 𝟙 x) := by
  apply Iso.ext
  dsimp +instances [core, association, TripleComponent.component, FiniteHigherCell.appIso,
    prependEqIso, normalizedAssociation]
  simp [PseudofunctorMapping.preTrans]

def diagram : Diagram I where
  toCore := core (B := B)
  pentagon h k l m := by
    intro x
    apply Iso.ext
    dsimp [Core.chain, NaturalQuad.Data.components,
      IndexedPentagon.Quad.longRoute, IndexedPentagon.Quad.shortRoute,
      IndexedPentagon.Quad.edge01, IndexedPentagon.Quad.edge12,
      IndexedPentagon.Quad.edge23, IndexedPentagon.Quad.edge04,
      IndexedPentagon.Quad.edge43, IndexedPentagon.Quad.mappedMiddle]
    simp only [component_identity]
    dsimp only [core]
    simp only [comparison_naturality, comparison_app]
    dsimp +instances [whiskerRightIso, whiskerLeftIso]
    bicategory

end ConstantIndexedCone

end SquareKit.FiniteOverlap
