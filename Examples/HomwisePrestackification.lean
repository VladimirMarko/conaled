import SquareKit.HomwisePrestackification.ArrowRecovery
import SquareKit.HomwisePrestackification
import Examples.ArrowSheafification
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Applications of native homwise prestackification

The weak action has a nonidentity compositor and noncommuting fiber arrows.
The opens examples use the original topology, including empty and joint covers.
-/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Examples.HomwisePrestackification

open CategoryTheory Opposite Bicategory
open SquareKit.HomwisePrestackification
open scoped Pseudofunctor.StrongTrans

section Universes

universe u v w
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v, w})
variable [∀ X : C, IsGroupoid (F.obj (.mk (op X)))]

/-- The standard universe works from Mathlib instances, with no resizing premise. -/
example : (prestackify J F).IsPrestack J := inferInstance
example (X : C) : IsGroupoid ((prestackify J F).obj (.mk (op X))) := inferInstance
example (T : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max u v, w}) [T.IsPrestack J] :
    (prestackify J F ⟶ T) ≌ (F ⟶ T) := universalEquivalence J F T

end Universes

namespace WeakAction

abbrev A := Multiplicative (ZMod 2)
abbrev Base := SingleObj A
abbrev G := Equiv.Perm (Fin 3) × A
abbrev B := SingleObj G
abbrev point : Base := SingleObj.star A
abbrev star : B := SingleObj.star G

def centralAut (a : ZMod 2) : 𝟭 B ≅ 𝟭 B where
  hom :=
    { app _ := (1, Multiplicative.ofAdd a)
      naturality _ _ f := by
        change G at f
        change (1, Multiplicative.ofAdd a) * f = f * (1, Multiplicative.ofAdd a)
        apply Prod.ext
        · change (1 : Equiv.Perm (Fin 3)) * f.1 = f.1 * 1
          rw [one_mul, mul_one]
        · change a + f.2.toAdd = f.2.toAdd + a
          exact add_comm _ _ }
  inv :=
    { app _ := (1, Multiplicative.ofAdd (-a))
      naturality _ _ f := by
        change G at f
        change (1, Multiplicative.ofAdd (-a)) * f = f * (1, Multiplicative.ofAdd (-a))
        apply Prod.ext
        · change (1 : Equiv.Perm (Fin 3)) * f.1 = f.1 * 1
          rw [one_mul, mul_one]
        · change -a + f.2.toAdd = f.2.toAdd + -a
          exact add_comm _ _ }
  hom_inv_id := by
    ext M
    change (1, Multiplicative.ofAdd (-a)) * (1, Multiplicative.ofAdd a) = (1 : G)
    apply Prod.ext
    · simp
    · change -a + a = 0
      exact neg_add_cancel a
  inv_hom_id := by
    ext M
    change (1, Multiplicative.ofAdd a) * (1, Multiplicative.ofAdd (-a)) = (1 : G)
    apply Prod.ext
    · simp
    · change a + -a = 0
      exact add_neg_cancel a

def degree {X Y : Baseᵒᵖ} (f : X ⟶ Y) : ZMod 2 :=
  Multiplicative.toAdd (show A from f.unop)

@[simp] theorem degree_comp {X Y Z : Baseᵒᵖ} (f : X ⟶ Y) (g : Y ⟶ Z) :
    degree (f ≫ g) = degree f + degree g := rfl

@[simp] theorem degree_id (X : Baseᵒᵖ) : degree (𝟙 X) = 0 := rfl

/-- The normalized central two-cocycle `c(a,b)=ab` gives a genuinely weak action. -/
def action : LocallyDiscrete Baseᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  LocallyDiscrete.mkPseudofunctor
    (fun _ => Cat.of B)
    (fun _ => (𝟭 B).toCatHom)
    (fun _ => Iso.refl _)
    (fun f g => Cat.Hom.isoMk (centralAut (degree f * degree g)))
    (by
      intro W X Y Z f g h
      ext M
      simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app,
        Cat.associator_hom_app, eqToHom_refl, Cat.Hom₂.id_app,
        Cat.Hom.isoMk_hom, Cat.Hom.isoMk_inv, Category.id_comp]
      change (((1, Multiplicative.ofAdd (-(degree f * degree (g ≫ h)))) *
        (1, Multiplicative.ofAdd (-(degree g * degree h)))) *
          (1, Multiplicative.ofAdd (degree f * degree g))) *
            (1, Multiplicative.ofAdd (degree (f ≫ g) * degree h)) = (1 : G)
      apply Prod.ext
      · simp
      · change (-(degree f * (degree g + degree h)) +
          -(degree g * degree h) + degree f * degree g) +
            (degree f + degree g) * degree h = 0
        ring)
    (by
      intro X Y f
      ext M
      simp [centralAut]
      rfl)
    (by
      intro X Y f
      ext M
      simp [centralAut]
      rfl)

def s : point ⟶ point := Multiplicative.ofAdd (1 : ZMod 2)

instance (X : Base) : IsGroupoid (action.obj (.mk (op X))) :=
  inferInstanceAs (IsGroupoid B)

theorem compositor_nonidentity :
    ((action.mapComp s.op.toLoc s.op.toLoc).hom.toNatTrans.app star) ≠ 𝟙 star := by
  intro h
  have hh := congrArg (fun g : G => g.2.toAdd) h
  change (1 : ZMod 2) * 1 = 0 at hh
  norm_num at hh

/-- The actual unit preserves the nontrivial coherence arrow. -/
theorem corrected_compositor_nonidentity :
    (((prestackify ⊥ action).mapComp s.op.toLoc s.op.toLoc).hom.toNatTrans.app
      (ofObj ⊥ action star)) ≠ 𝟙 (ofObj ⊥ action star) := by
  intro h
  apply compositor_nonidentity
  apply (unitFunctor ⊥ action point).map_injective
  change unitHom ⊥ action _ = unitHom ⊥ action (𝟙 star)
  rw [unitHom_id]
  have hh := prestackify_mapComp'_hom_app ⊥ action s s (s ≫ s) rfl star
  simp only [op_comp, Quiver.Hom.comp_toLoc, Pseudofunctor.mapComp'_eq_mapComp] at hh
  erw [← hh]
  exact h

def centralModification : (𝟙 action) ⟶ (𝟙 action) where
  as.app _ := Cat.Hom₂.ofNatTrans (centralAut 1).hom
  as.naturality f := by
    ext M
    simp [centralAut]
    change (1 : G) * (1, Multiplicative.ofAdd (1 : ZMod 2)) =
      (1, Multiplicative.ofAdd (1 : ZMod 2)) * (1 : G)
    rw [one_mul, mul_one]

theorem centralModification_nonidentity : centralModification ≠ 𝟙 (𝟙 action) := by
  intro h
  have hh := congrArg (fun k => (k.as.app (.mk (op point))).toNatTrans.app star) h
  have hz := congrArg (fun g : G => g.2.toAdd) hh
  change (1 : ZMod 2) = 0 at hz
  exact one_ne_zero hz

/-- All modifications are retained by the reflection, including this central automorphism. -/
theorem recovered_modification_nonidentity :
    (universalEquivalence ⊥ action action).inverse.map centralModification ≠ 𝟙 _ := by
  intro h
  apply centralModification_nonidentity
  apply (universalEquivalence ⊥ action action).inverse.map_injective
  erw [CategoryTheory.Functor.map_id]
  exact h

theorem modification_recovery :
    (universalEquivalence ⊥ action action).functor.map
        ((universalEquivalence ⊥ action action).inverse.map centralModification) =
      (universalEquivalence ⊥ action action).counitIso.hom.app (𝟙 action) ≫
        centralModification ≫ (universalEquivalence ⊥ action action).counitIso.inv.app (𝟙 action) :=
  Equivalence.fun_inv_map (universalEquivalence ⊥ action action) _ _ centralModification

def a : star ⟶ star := (Equiv.swap (0 : Fin 3) 1, (1 : A))
def b : star ⟶ star := (Equiv.swap (1 : Fin 3) 2, (1 : A))

theorem noncommuting_arrows :
    a ≫ b ≠ b ≫ a := by
  change (Equiv.swap (1 : Fin 3) 2, (1 : A)) * (Equiv.swap (0 : Fin 3) 1, (1 : A)) ≠
    (Equiv.swap (0 : Fin 3) 1, (1 : A)) * (Equiv.swap (1 : Fin 3) 2, (1 : A))
  decide

theorem corrected_noncommuting :
    unitHom ⊥ action (X := point) a ≫ unitHom ⊥ action (X := point) b ≠
      unitHom ⊥ action (X := point) b ≫ unitHom ⊥ action (X := point) a := by
  intro h
  apply noncommuting_arrows
  apply (unitFunctor ⊥ action point).map_injective
  change unitHom ⊥ action (X := point) (a ≫ b) = unitHom ⊥ action (X := point) (b ≫ a)
  rw [unitHom_comp, unitHom_comp]
  exact h

end WeakAction

namespace OriginalSite

open TopologicalSpace SquareKit
open Examples.ArrowSheafification
open SquareKit.HomwisePrestackification.ArrowRecovery

abbrev J := LocallyConstantSheaf.site X

theorem raw_empty_identifies :
    unitHom J (rawInput X G) (M := rawPoint X G ⊥) (N := rawPoint X G ⊥) flip =
      unitHom J (rawInput X G) (M := rawPoint X G ⊥) (N := rawPoint X G ⊥) (1 : G) := by
  apply (rawLabelEquiv X G ⊥).injective
  change (rawEquivalence X G ⊥).functor.map _ = (rawEquivalence X G ⊥).functor.map _
  rw [raw_unit, raw_unit]
  apply LocallyConstant.ext
  intro p
  exact p.property.elim

theorem raw_unit_not_faithful : ¬ (unitFunctor J (rawInput X G) ⊥).Faithful := by
  intro h
  apply flip_ne_one
  exact (unitFunctor J (rawInput X G) ⊥).map_injective raw_empty_identifies

def newArrow :
    ofObj J (normalizedInput X G) (normalizedPoint X G ⊤) ⟶
      ofObj J (normalizedInput X G) (normalizedPoint X G ⊤) :=
  (normalizedLabelEquiv X G ⊤).symm varying

theorem newArrow_restricts (b : Bool) :
    (restriction J (normalizedInput X G) (homOfLE le_top : singleton b ⟶ ⊤)).map newArrow =
      unitHom J (normalizedInput X G) (M := normalizedPoint X G (singleton b))
        (N := normalizedPoint X G (singleton b)) (localLabel b) := by
  apply (normalizedLabelEquiv X G (singleton b)).injective
  rw [normalized_label_restriction]
  change (LocallyConstantGroup.data X G).map _ ((normalizedLabelEquiv X G ⊤)
      ((normalizedLabelEquiv X G ⊤).symm varying)) =
    (normalizedEquivalence X G (singleton b)).functor.map _
  rw [Equiv.apply_symm_apply, normalized_unit]
  exact varying_restricts b

theorem newArrow_not_original :
    ¬ ∃ g : ArrowSheafification.constants X G ⊤,
      unitHom J (normalizedInput X G) (M := normalizedPoint X G ⊤)
        (N := normalizedPoint X G ⊤) g = newArrow := by
  rintro ⟨g, h⟩
  have hl := congrArg (normalizedLabelEquiv X G ⊤) h
  change (normalizedEquivalence X G ⊤).functor.map (unitHom _ _ g) =
    (normalizedLabelEquiv X G ⊤) ((normalizedLabelEquiv X G ⊤).symm varying) at hl
  rw [normalized_unit, Equiv.apply_symm_apply] at hl
  have hc := g.property ⟨false, trivial⟩ ⟨true, trivial⟩
  rw [hl] at hc
  exact flip_ne_one hc.symm

def emptyInput : LocallyDiscrete (Opens X)ᵒᵖ ⥤ᵖ Cat.{0, 0} :=
  ((Functor.const (Opens X)ᵒᵖ).obj (Cat.of (Discrete PEmpty.{1}))).toPseudofunctor'

def emptyCover : ∀ i : PEmpty.{1}, (fun _ : PEmpty.{1} => (⊥ : Opens X)) i ⟶ ⊥ :=
  fun i => i.elim

theorem empty_covering : Sieve.ofArrows _ emptyCover ∈ J ⊥ := by
  intro x hx
  exact hx.elim

def emptyDescent : (prestackify J emptyInput).DescentData emptyCover where
  obj i := i.elim
  hom _ _ _ _ _ _ := by contradiction
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ := by contradiction
  hom_self _ _ _ _ _ := by contradiction
  hom_comp _ _ _ _ _ _ _ _ _ _ _ := by contradiction

/-- Homwise correction leaves the original site's empty-cover object gap visible. -/
theorem empty_corrected_not_stack : ¬ (prestackify J emptyInput).IsStack J := by
  intro h
  have := (prestackify J emptyInput).isEquivalence_toDescentData emptyCover empty_covering
  exact ((prestackify J emptyInput).toDescentData emptyCover).objPreimage emptyDescent |>.obj.as.elim

/-- Local objects on proper opens, but no object on the whole two-point space. -/
abbrev PartialObject (U : Opens X) := Discrete (PLift (U ≠ ⊤))

def partialRestriction {U V : Opens X} (q : V ⟶ U) :
    PartialObject U ⥤ PartialObject V :=
  Discrete.functor (fun M => Discrete.mk ⟨fun h => M.down
    (top_le_iff.mp (h ▸ q.le))⟩)

def partialFunctor : (Opens X)ᵒᵖ ⥤ Cat.{0, 0} where
  obj U := Cat.of (PartialObject U.unop)
  map q := (partialRestriction q.unop).toCatHom
  map_id U := by
    apply Cat.Hom.ext
    apply Discrete.functor_ext
    intro M
    rfl
  map_comp f g := by
    apply Cat.Hom.ext
    apply Discrete.functor_ext
    intro M
    rfl

def partialInput := partialFunctor.toPseudofunctor'

instance (U : Opens X) : Subsingleton (partialInput.obj (.mk (op U))) :=
  inferInstanceAs (Subsingleton (PartialObject U))

instance (U : Opens X) (M N : partialInput.obj (.mk (op U))) : Subsingleton (M ⟶ N) :=
  inferInstanceAs (Subsingleton ((show PartialObject U from M) ⟶ (show PartialObject U from N)))

instance (U : Opens X) : IsGroupoid (partialInput.obj (.mk (op U))) :=
  inferInstanceAs (IsGroupoid (PartialObject U))

def jointCover (b : Bool) : singleton b ⟶ (⊤ : Opens X) := homOfLE le_top

theorem joint_covering : Sieve.ofArrows singleton jointCover ∈ J ⊤ := by
  intro b hb
  refine ⟨singleton b, jointCover b, Sieve.ofArrows_mk _ _ b, ?_⟩
  rfl

theorem singleton_ne_top (b : Bool) : singleton b ≠ ⊤ := by
  intro h
  have hn : (!b) ∈ singleton b := h ▸ trivial
  cases b <;> cases hn

def jointDescent : partialInput.DescentData jointCover where
  obj b := Discrete.mk ⟨singleton_ne_top b⟩
  hom _ _ _ _ _ _ _ _ := eqToHom (Subsingleton.elim _ _)
  pullHom_hom _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  hom_self _ _ _ _ _ := Subsingleton.elim _ _
  hom_comp _ _ _ _ _ _ _ _ _ _ _ := Subsingleton.elim _ _

def correctedJointDescent : (prestackify J partialInput).DescentData jointCover :=
  StackDescentTransformation.mapObj (unit J partialInput) jointCover jointDescent

/-- Jointly covered local objects still need effective object completion. -/
theorem joint_corrected_not_stack : ¬ (prestackify J partialInput).IsStack J := by
  intro h
  have := (prestackify J partialInput).isEquivalence_toDescentData jointCover joint_covering
  exact (((prestackify J partialInput).toDescentData jointCover).objPreimage
    correctedJointDescent).obj.as.down rfl

end OriginalSite

end Examples.HomwisePrestackification
