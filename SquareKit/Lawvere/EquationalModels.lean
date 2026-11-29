import SquareKit.Lawvere.EquationalExtensions
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! Quotient restriction identifies all Set models satisfying the equations, including morphisms. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace SquareKit.Lawvere.Operations.Extension
open CategoryTheory
universe u w
variable {O : Operations.{u}}

/-- Satisfaction is invariant under algebra isomorphism. -/
theorem satisfies_iso (c : Extension O) {A B : O.Algebra.{u,w}} (e : A ≅ B) :
    c.Satisfies A ↔ c.Satisfies B := by
  have transport {A B : O.Algebra.{u,w}} (e : A ≅ B) (h : c.Satisfies A) : c.Satisfies B := by
    intro n s t hr x
    have hx : (fun i => e.hom.toFun (e.inv.toFun (x i))) = x :=
      funext (fun i => congrArg (fun f => f.toFun (x i)) e.inv_hom_id)
    have he := congrArg e.hom.toFun (h n s t hr (fun i => e.inv.toFun (x i)))
    rw [e.hom.map_act, e.hom.map_act, hx] at he
    exact he
  exact ⟨transport e, transport e.symm⟩

/-- Interpret quotient operations by the original evaluation. -/
def descend (c : Extension O) (A : O.Algebra.{u,w}) (h : c.Satisfies A) :
    c.quotient.Algebra.{u,w} where
  Carrier := A.Carrier
  act t x := Quotient.liftOn t (fun s => A.act s x) (fun s t hr => h _ s t hr x)
  var_act := A.var_act
  subst_act t σ x := by
    induction t using Quotient.inductionOn with
    | _ t =>
      change A.act (O.subst t _) x = _
      rw [A.subst_act]
      congr 1
      funext i
      exact congrArg (fun q => Quotient.liftOn q (fun s => A.act s x)
        (fun s t hr => h _ s t hr x)) (Quotient.out_eq (σ i))

theorem restrict_satisfies (c : Extension O) (A : c.quotient.Algebra.{u,w}) :
    c.Satisfies ((Algebra.restrict c.projection).obj A) := by
  intro n s t h x
  exact congrArg (fun q => A.act q x) (Quotient.sound h)

abbrev SatisfyingAlgebra (c : Extension O) :=
  ObjectProperty.FullSubcategory (c.Satisfies : O.Algebra.{u,w} → Prop)

def restriction (c : Extension O) : c.quotient.Algebra.{u,w} ⥤ c.SatisfyingAlgebra :=
  ObjectProperty.lift _ (Algebra.restrict c.projection) c.restrict_satisfies

def descent (c : Extension O) : c.SatisfyingAlgebra.{u,w} ⥤ c.quotient.Algebra.{u,w} where
  obj A := c.descend A.obj A.property
  map f := ⟨f.hom.toFun, fun t x => Quotient.inductionOn t (fun t => f.hom.map_act t x)⟩

def descentUnit (c : Extension O) :
    𝟭 c.SatisfyingAlgebra.{u,w} ≅ c.descent ⋙ c.restriction :=
  NatIso.ofComponents (fun A => ObjectProperty.isoMk _ (Iso.refl A.obj))
    (by intro A B f; rfl)

def descentCounit (c : Extension O) :
    c.restriction ⋙ c.descent ≅ 𝟭 c.quotient.Algebra.{u,w} :=
  NatIso.ofComponents (fun A =>
    { hom := ⟨id, fun t x => Quotient.inductionOn t (fun _ => rfl)⟩
      inv := ⟨id, fun t x => Quotient.inductionOn t (fun _ => rfl)⟩
      hom_inv_id := rfl
      inv_hom_id := rfl }) (by intro A B f; rfl)

def algebraEquivalence (c : Extension O) :
    c.SatisfyingAlgebra.{u,w} ≌ c.quotient.Algebra.{u,w} :=
  CategoryTheory.Equivalence.mk c.descent c.restriction c.descentUnit c.descentCounit

/-- A categorical model satisfies equations on its recovered generator algebra. -/
def ModelSatisfies (c : Extension O) (M : Model O.theory (Type w)) : Prop :=
  c.Satisfies (Recovery.algebra M)

abbrev SatisfyingModel (c : Extension O) :=
  ObjectProperty.FullSubcategory (c.ModelSatisfies : Model O.theory (Type w) → Prop)

theorem model_restrict_satisfies (c : Extension O) (M : Model c.quotient.theory (Type w)) :
    c.ModelSatisfies ((Model.restrict c.theoryProjection).obj M) := by
  intro n s t h x
  exact (Recovery.act_restrict c.projection M s x).trans
    ((congrArg (fun q => (Recovery.algebra M).act q x) (Quotient.sound h)).trans
      (Recovery.act_restrict c.projection M t x).symm)

/-- This functor is actual precomposition along the quotient projection. -/
def modelRestriction (c : Extension O) :
    Model c.quotient.theory (Type w) ⥤ c.SatisfyingModel :=
  ObjectProperty.lift _ (Model.restrict c.theoryProjection) c.model_restrict_satisfies

def modelRestrictionFullyFaithful (c : Extension O) :
    c.modelRestriction.{u,w}.FullyFaithful where
  preimage {M N} η :=
    { app X := η.hom.app ⟨X.size⟩
      naturality X Y f := by
        have h := η.hom.naturality (show (⟨X.size⟩ : O.Context) ⟶ ⟨Y.size⟩ from
          fun i => (f i).out)
        have hf : (fun i => c.projection.map (f i).out) = f :=
          funext (fun i => Quotient.out_eq (f i))
        change M.toFunctor.map (fun i => c.projection.map (f i).out) ≫ η.hom.app ⟨Y.size⟩ =
          η.hom.app ⟨X.size⟩ ≫ N.toFunctor.map (fun i => c.projection.map (f i).out) at h
        simpa only [hf] using h }
  map_preimage η := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext X
    cases X
    rfl
  preimage_map η := by
    apply NatTrans.ext
    funext X
    cases X
    rfl

instance (c : Extension O) : c.modelRestriction.{u,w}.IsEquivalence where
  faithful := c.modelRestrictionFullyFaithful.faithful
  full := c.modelRestrictionFullyFaithful.full
  essSurj := ⟨fun M =>
    ⟨(c.descend (Recovery.algebra M.obj) M.property).model,
      ⟨ObjectProperty.isoMk _ (Recovery.modelIso M.obj)⟩⟩⟩

/-- Equivalence with the full subcategory, so no additional condition is imposed on model maps. -/
def modelEquivalence (c : Extension O) :
    Model c.quotient.theory (Type w) ≌ c.SatisfyingModel := c.modelRestriction.asEquivalence

/-- The same-universe convention includes every finite quotient free model used for completeness. -/
def models (c : Extension O) : Set (Model O.theory (Type u)) := c.ModelSatisfies

theorem algebra_model_satisfies (c : Extension O) (A : O.Algebra.{u,w}) :
    c.ModelSatisfies A.model ↔ c.Satisfies A :=
  (c.satisfies_iso (Algebra.recoveryUnitIso.app A)).symm

theorem complete_models (c : Extension O) {n} (s t : O.Op n) :
    c.Rel s t ↔ ∀ M ∈ c.models, ∀ x, (Recovery.algebra M).act s x =
      (Recovery.algebra M).act t x := by
  constructor
  · intro h M hM x; exact hM n s t h x
  · intro h
    apply (c.complete s t).2
    intro A hA x
    let e : A ≅ Recovery.algebra A.model := Algebra.recoveryUnitIso.app A
    have he := congrArg e.inv.toFun
      (h A.model ((c.algebra_model_satisfies A).2 hA) (fun i => e.hom.toFun (x i)))
    rw [e.inv.map_act, e.inv.map_act] at he
    have hx : (fun i => e.inv.toFun (e.hom.toFun (x i))) = x :=
      funext (fun i => congrArg (fun f => f.toFun (x i)) e.hom_inv_id)
    rwa [hx] at he

/-- More closed equations mean fewer models; completeness proves the converse. -/
theorem le_iff_models (c d : Extension O) : c ≤ d ↔ d.models ⊆ c.models := by
  constructor
  · intro h M hM n s t hr x; exact hM n s t (h n hr) x
  · intro h n s t hr
    exact (d.complete_models s t).2 (fun M hM x => h hM n s t hr x)

theorem models_injective : Function.Injective (models (O := O)) := by
  intro c d h
  exact le_antisymm ((le_iff_models c d).2 (by rw [h]))
    ((le_iff_models d c).2 (by rw [h]))

/-- Equational subclasses are actual sets of models definable by equations of the fixed theory. -/
abbrev EquationalClass (O : Operations.{u}) :=
  {K : Set (Model O.theory (Type u)) // ∃ c : Extension O, c.models = K}

/-- Closing a raw equation set does not change its model class. -/
theorem models_closure (R : Equations O) :
    (closure R).models = {M | ∀ n (s t : O.Op n), R n s t →
      ∀ x, (Recovery.algebra M).act s x = (Recovery.algebra M).act t x} := by
  ext M
  exact satisfies_closure R (Recovery.algebra M)

/-- The equational-class predicate is equivalent to definability by arbitrary raw equations. -/
theorem equationalClass_iff_raw (K : Set (Model O.theory (Type u))) :
    (∃ c : Extension O, c.models = K) ↔
      ∃ R : Equations O, {M | ∀ n (s t : O.Op n), R n s t →
        ∀ x, (Recovery.algebra M).act s x = (Recovery.algebra M).act t x} = K := by
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨fun _ => c.Rel, rfl⟩
  · rintro ⟨R, h⟩; exact ⟨closure R, (models_closure R).trans h⟩

/-- Order-reversing correspondence, with both inverse laws justified by free-model completeness. -/
def modelClassOrderIso : Extension O ≃o (EquationalClass O)ᵒᵈ where
  toFun c := ⟨c.models, c, rfl⟩
  invFun K := Classical.choose K.property
  left_inv c := models_injective (Classical.choose_spec
    (show ∃ d : Extension O, d.models = c.models from ⟨c, rfl⟩))
  right_inv K := Subtype.ext (Classical.choose_spec K.property)
  map_rel_iff' := by intro c d; exact (le_iff_models c d).symm

/-- Arbitrary joins impose the equations from every extension. -/
theorem models_sSup (C : Set (Extension O)) :
    (sSup C).models = {M | ∀ c ∈ C, M ∈ c.models} := by
  ext M
  change (sSup C).Satisfies (Recovery.algebra M) ↔
    ∀ c ∈ C, c.Satisfies (Recovery.algebra M)
  simp only [satisfies_iff_le_valid, sSup_le_iff]

end SquareKit.Lawvere.Operations.Extension
