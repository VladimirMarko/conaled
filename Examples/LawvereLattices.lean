import SquareKit.Lawvere.Quotients
import SquareKit.Lawvere.PresentedLattices
import SquareKit.Lawvere.GroupLattices
import SquareKit.Lawvere.ModelLattices
import Examples.LawvereRecovery

/-! Carrier-level uses and scope checks for Lawvere subalgebras and quotients. -/

namespace Examples.LawvereLattices
open SquareKit.Lawvere SquareKit.Lawvere.Operations CategoryTheory
universe u w

/-- This theory has projections and no constants, so empty carriers are permitted. -/
def projections : Operations.{u} where
  Op n := ULift.{u} (Fin n)
  var i := ⟨i⟩
  subst t σ := σ t.down
  var_subst _ _ := rfl
  subst_var _ := rfl
  subst_assoc _ _ _ := rfl

def projectionAction (X : Type w) : Action projections.{u} X where
  act t x := x t.down
  var_act _ _ := rfl
  subst_act _ _ _ := rfl

example : (⊥ : (projectionAction.{u,w} PEmpty).Subalgebra) = ⊤ := by
  apply SetLike.ext
  exact fun x => PEmpty.elim x

example (c : (projectionAction.{u,w} PEmpty).Congruence) :
    IsEmpty (Quotient (Action.Congruence.setoid c)) :=
  ⟨fun q => Quotient.inductionOn q (fun x => PEmpty.elim x)⟩

/-- Numerals and subset constructors need no caller-installed first-order instances. -/
def evens : (projectionAction Nat).Subalgebra :=
  Action.Subalgebra.ofClosed {x | x % 2 = 0} (fun t _ hx => hx t.down)

example : 4 ∈ evens := by
  change 4 % 2 = 0
  decide

def parity : (projectionAction Nat).Congruence :=
  Action.Congruence.ofSetoid (Setoid.ker (fun x : Nat => x % 2))
    (fun t _ _ h => h t.down)

example : Action.Congruence.rel parity 2 4 := rfl

example : Action.Congruence.quotientMap parity 2 =
    Action.Congruence.quotientMap parity 4 :=
  (Action.Congruence.quotientMap_eq parity 2 4).2 rfl

theorem evens_saturated : Action.Congruence.Saturated parity evens := by
  intro x y h hx
  change y % 2 = 0
  exact h.symm.trans hx

example (S : Set {S : (projectionAction Nat).Subalgebra //
    Action.Congruence.Saturated parity S}) :
    (sSup S).val = parity.saturate (sSup (Subtype.val '' S)) :=
  parity.saturated_sSup_val S

example :
    (parity.subalgebraCorrespondence
      (parity.subalgebraCorrespondence.symm ⟨evens, evens_saturated⟩)).val = evens :=
  congrArg Subtype.val (parity.subalgebraCorrespondence.apply_symm_apply _)

namespace GeneratedJoin

def zeroOne : (projectionAction (Fin 3)).Congruence :=
  Action.Congruence.ofSetoid (Setoid.ker (fun x : Fin 3 => x == 2))
    (fun t _ _ h => h t.down)

def oneTwo : (projectionAction (Fin 3)).Congruence :=
  Action.Congruence.ofSetoid (Setoid.ker (fun x : Fin 3 => x == 0))
    (fun t _ _ h => h t.down)

/-- Neither input relates the endpoints, but the generated join must do so. -/
example : ¬ (Action.Congruence.rel zeroOne 0 2 ∨ Action.Congruence.rel oneTwo 0 2) := by
  change ¬ ((false : Bool) = true ∨ (true : Bool) = false)
  decide

example : Action.Congruence.rel (sSup {zeroOne, oneTwo}) 0 2 := by
  change (sSup {zeroOne, oneTwo}).r (0 : Fin 3) (2 : Fin 3)
  rw [Algebra.Congruence.sSup_eq_generated]
  apply (Algebra.Congruence.generated _).trans (b := (1 : Fin 3))
  · exact Algebra.Congruence.le_generated _ ⟨zeroOne, by simp, rfl⟩
  · exact Algebra.Congruence.le_generated _ ⟨oneTwo, by simp, rfl⟩

end GeneratedJoin

def functions (X : Type w) : Operations.{w} where
  Op n := (Fin n → X) → X
  var i x := x i
  subst t σ x := t (fun i => σ i x)
  var_subst _ _ := rfl
  subst_var _ := rfl
  subst_assoc _ _ _ := rfl

def evaluation (X : Type w) : Action (functions X) X where
  act t x := t x
  var_act _ _ := rfl
  subst_act _ _ _ := rfl

def incompatible : Setoid (Fin 3) := Setoid.ker (fun x => x == 2)

/-- An equivalence relation alone cannot justify quotient operations. -/
theorem incompatible_not_congruence :
    ¬ ∃ c : (evaluation (Fin 3)).Congruence, c.toSetoid = incompatible := by
  rintro ⟨c, hc⟩
  let t : (functions (Fin 3)).Op 1 := fun x => if x 0 = 0 then 1 else 2
  have hxy : ∀ _ : Fin 1, c.r (0 : Fin 3) (1 : Fin 3) := by
    intro _
    rw [hc]
    rfl
  have hout := c.compatible t (fun _ => (0 : Fin 3)) (fun _ => (1 : Fin 3)) hxy
  change c.toSetoid.r _ _ at hout
  rw [hc] at hout
  have hn : ¬ incompatible.r (t (fun _ => 0)) (t (fun _ => 1)) := by
    change ¬ (false : Bool) = true
    decide
  exact hn hout

/-- Nullary closure excludes a subset missing its interpreted constant. -/
theorem missing_constant :
    ¬ ∃ S : (evaluation Nat).Subalgebra, (S : Set Nat) = {x | x ≠ 0} := by
  rintro ⟨S, hS⟩
  have h := Action.Subalgebra.constant_mem S (fun _ => 0)
  change (0 : Nat) ∈ (S : Set Nat) at h
  rw [hS] at h
  exact h rfl

noncomputable section
namespace Unary
open Examples.Lawvere

abbrev presentation := unaryPresentation unaryInvolution
abbrev boolAction : Action presentation.operations Bool := (presentation.algebra boolUnary).action
abbrev pairAction : Action presentation.operations (Bool × Bool) :=
  (Algebra.product boolAction.algebra boolAction.algebra).action

/-- A native unary invariant subset supplies a subalgebra without word induction at the call site. -/
def diagonal : pairAction.Subalgebra :=
  presentation.subalgebraOfSymbols pairAction {p | p.1 = p.2} (by
    intro _ x hx
    exact congrArg Bool.not (hx (0 : Fin 1)))

example : (false, false) ∈ diagonal := rfl
example : (false, true) ∉ diagonal := Bool.false_ne_true

/-- Generating from one point includes its unary orbit, not just the seed subset. -/
example : Action.Subalgebra.closure pairAction {(false, false)} = diagonal := by
  apply le_antisymm
  · apply (Action.Subalgebra.closure_le _ _).2
    rintro p rfl
    rfl
  · rintro ⟨a, b⟩ h
    change a = b at h
    subst b
    have hfalse : (false, false) ∈ Action.Subalgebra.closure pairAction {(false, false)} :=
      Action.Subalgebra.subset_closure _ rfl
    cases a
    · exact hfalse
    · exact Action.Subalgebra.act_mem _ (presentation.symbol ())
        (fun _ => (false, false)) (fun _ => hfalse)

def second : pairAction.Hom boolAction :=
  presentation.homOfSymbols pairAction boolAction Prod.snd (fun _ _ => rfl)

def sameSecond : pairAction.Congruence :=
  presentation.congruenceOfSymbols pairAction (Setoid.ker Prod.snd)
    (fun _ _ _ h => congrArg Bool.not (h (0 : Fin 1)))

example : sameSecond = Algebra.Congruence.kernel second :=
  Algebra.Congruence.ext (fun _ _ => Iff.rfl)

example : Action.Congruence.rel sameSecond (false, false) (true, false) := rfl

/-- The diagonal is closed but is not a union of the kernel classes. -/
example : ¬ Action.Congruence.Saturated sameSecond diagonal := by
  intro h
  exact Bool.false_ne_true (h (x := (false, false)) (y := (true, false)) rfl rfl).symm

example : sameSecond.saturate diagonal = ⊤ := by
  apply SetLike.ext
  intro p
  constructor
  · intro _
    trivial
  · intro _
    exact ⟨(p.2, p.2), rfl, Quotient.sound (show sameSecond.r (p.2, p.2) p from rfl)⟩

example :
    (Algebra.Congruence.quotientKernelIso second (fun b => ⟨(false, b), rfl⟩)).hom.toFun
      ((Algebra.Congruence.kernel second).mkHom.toFun (true, false)) = false :=
  Algebra.Congruence.quotientKernelIso_mk second _ _

end Unary

namespace Group
variable {G : Type w} [Group G]

/-- The binary multiplication calculation uses the shared all-arity quotient equation. -/
example (c : Con G) (a b : G) :
    (Groups.quotientIso c).hom.toFun
      ((Groups.ofCon c).quotient.act (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)
        (fun i => (Groups.ofCon c).mkHom.toFun (![a, b] i))) = c.mk' (a * b) := by
  have h := Groups.native_quotient_evaluation c
    (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) ![a, b]
  change _ = c.mk' (FreeGroup.lift ![a, b] (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1)) at h
  simpa only [map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one] using h

example (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) :
    (Groups.subgroupCorrespondence (QuotientGroup.con N) H).val =
      H.comap (QuotientGroup.mk' N) :=
  Groups.subgroupCorrespondence_eq_native N H

example (N : Subgroup G) [N.Normal] (H : Subgroup (G ⧸ N)) [H.Normal] :
    (Groups.normalQuotientCorrespondence N ⟨H, inferInstance⟩).val =
      H.comap (QuotientGroup.mk' N) :=
  Groups.normalQuotientCorrespondence_coe N H

/-- Nullary evaluation uses the same quotient theorem as multiplication. -/
example (c : Con G) :
    (Groups.quotientIso c).hom.toFun
      ((Groups.ofCon c).quotient.act (1 : FreeGroup (Fin 0)) Fin.elim0) = 1 := by
  have h := Groups.native_quotient_evaluation c (1 : FreeGroup (Fin 0))
    (Fin.elim0 : Fin 0 → G)
  have htuple : (fun i => (Groups.ofCon c).mkHom.toFun (Fin.elim0 i)) = Fin.elim0 :=
    funext (fun i => i.elim0)
  rw [htuple] at h
  change _ = c.mk' (FreeGroup.lift (Fin.elim0 : Fin 0 → G) 1) at h
  simpa only [map_one] using h

end Group

namespace Transport
variable {O : Operations.{u}} {A : O.Algebra.{u,w}} {X Y : Type w}

example (e : A.Carrier ≃ X) (S : A.Subalgebra) (x : A.Carrier) :
    e x ∈ Algebra.Subalgebra.transport e S ↔ x ∈ S :=
  Algebra.Subalgebra.mem_transport e S x

example (e : A.Carrier ≃ X) (c : A.Congruence) (x y : A.Carrier) :
    (Algebra.Congruence.transport e c).r (e x) (e y) ↔ c.r x y :=
  Algebra.Congruence.transport_rel e c x y

example (e : A.Carrier ≃ X) (c : A.Congruence) (x : A.Carrier) :
    (Algebra.Congruence.quotientIso (A.transportIso e) c).hom.toFun (c.mkHom.toFun x) =
      (Algebra.Congruence.transport e c).mkHom.toFun (e x) :=
  Algebra.Congruence.quotientIso_mk (A.transportIso e) c x

example (e : A.Carrier ≃ X) (f : X ≃ Y) (c : A.Congruence) :
    Algebra.Congruence.transport f (Algebra.Congruence.transport e c) =
      Algebra.Congruence.transport (e.trans f) c :=
  Algebra.Congruence.transport_trans e f c
end Transport

namespace Nonliteral
open Examples.LawvereRecovery

abbrev realAlgebra := smoothAlgebra ℝ
abbrev pairAlgebra := Algebra.product realAlgebra realAlgebra
abbrev wrappedReal := wrappedModel realAlgebra
abbrev wrappedPair := wrappedModel pairAlgebra

example (c : wrappedPair.Congruence)
    (S : Set {S : wrappedPair.Subalgebra // Model.Congruence.Saturated c S}) :
    (sSup S).val = c.saturate (sSup (Subtype.val '' S)) :=
  c.saturated_sSup_val S

def wrappedMap {A B : smoothOperations.Algebra} (f : A ⟶ B) :
    wrappedModel A ⟶ wrappedModel B := by
  change wrappedFunctor A ⟶ wrappedFunctor B
  exact (unwrapIso A).hom ≫ f.toNatTrans ≫ (unwrapIso B).inv

def second : wrappedPair ⟶ wrappedReal := wrappedMap (Algebra.productSnd _ _)
def diagonal : wrappedReal ⟶ wrappedPair := wrappedMap (Algebra.pair (𝟙 _) (𝟙 _))

instance : Mono diagonal := (Model.mono_iff_injective_generator diagonal).2 (by
  intro x y h
  apply ULift.ext
  funext i
  exact congrArg (fun z => (z.down i).1) h)

example (a b : ℝ) :
    (⟨fun _ => (a, b)⟩ : ULift (Fin 1 → ℝ × ℝ)) ∈
      (Model.Subalgebra.subobjectOrderIso wrappedPair).symm (Subobject.mk diagonal) ↔ a = b := by
  apply (Model.Subalgebra.mem_subobjectOrderIso_symm_mk diagonal _).trans
  constructor
  · rintro ⟨x, hx⟩
    have h := congrArg (fun z => z.down (0 : Fin 1)) hx
    exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
  · rintro rfl
    exact ⟨⟨fun _ => a⟩, rfl⟩

example (a b c : ℝ) :
    Model.Congruence.rel (Model.Congruence.kernel second)
      ⟨fun _ => (a, c)⟩ ⟨fun _ => (b, c)⟩ :=
  (Model.Congruence.kernel_rel second _ _).2 rfl

example (a b : ℝ) :
    Model.Congruence.quotientCarrier (Model.Congruence.kernel second)
      ((Model.Congruence.mkHom (Model.Congruence.kernel second)).app
        smoothOperations.theory.generator ⟨fun _ => (a, b)⟩) =
      Quotient.mk (Model.Congruence.kernel second).toSetoid ⟨fun _ => (a, b)⟩ :=
  Model.Congruence.quotientCarrier_mk _ _

/-- The same wrapped powers over the genuinely nonskeletal tagged theory. -/
abbrev tag : Model smoothOperations.theory (Type) ⥤ Model taggedTheory (Type) :=
  (Model.precomposeEquivalence (T := taggedTheory) (U := smoothOperations.theory)
    forgetTag.asEquivalence).functor
def taggedReal : Model taggedTheory (Type) := tag.obj wrappedReal
def taggedPair : Model taggedTheory (Type) := tag.obj wrappedPair
def taggedSecond : taggedPair ⟶ taggedReal := tag.map second
def taggedDiagonal : taggedReal ⟶ taggedPair := tag.map diagonal

instance : Mono taggedDiagonal := (Model.mono_iff_injective_generator taggedDiagonal).2 (by
  intro x y h
  apply ULift.ext
  funext i
  exact congrArg (fun z => (z.down i).1) h)

example (a b : ℝ) :
    (⟨fun _ => (a, b)⟩ : ULift (Fin 1 → ℝ × ℝ)) ∈
      (Model.Subalgebra.subobjectOrderIso taggedPair).symm (Subobject.mk taggedDiagonal) ↔
      a = b := by
  apply (Model.Subalgebra.mem_subobjectOrderIso_symm_mk taggedDiagonal _).trans
  constructor
  · rintro ⟨x, hx⟩
    have h := congrArg (fun z => z.down (0 : Fin 1)) hx
    exact (congrArg Prod.fst h).symm.trans (congrArg Prod.snd h)
  · rintro rfl
    exact ⟨⟨fun _ => a⟩, rfl⟩

example (a b c : ℝ) :
    Model.Congruence.rel (Model.Congruence.kernel taggedSecond)
      ⟨fun _ => (a, c)⟩ ⟨fun _ => (b, c)⟩ :=
  (Model.Congruence.kernel_rel taggedSecond _ _).2 rfl

example (a b : ℝ) :
    Model.Congruence.quotientCarrier (Model.Congruence.kernel taggedSecond)
      ((Model.Congruence.mkHom (Model.Congruence.kernel taggedSecond)).app
        taggedTheory.generator ⟨fun _ => (a, b)⟩) =
      Quotient.mk (Model.Congruence.kernel taggedSecond).toSetoid ⟨fun _ => (a, b)⟩ :=
  Model.Congruence.quotientCarrier_mk _ _

theorem taggedSecond_surjective : Function.Surjective (taggedSecond.app taggedTheory.generator) :=
  fun y => ⟨⟨fun i => ((0 : ℝ), y.down i)⟩, rfl⟩

example :
    Model.Congruence.mkHom (Model.Congruence.kernel taggedSecond) ≫
      (Model.Congruence.quotientKernelIso taggedSecond taggedSecond_surjective).hom = taggedSecond :=
  Model.Congruence.quotientKernelIso_comm _ _

end Nonliteral

namespace Relations
open CategoryTheory.Limits

/-- The supplied relation object has a wrapper, rather than being the canonical pair subtype. -/
def lifted := parity.relationAlgebra.transport (Equiv.ulift.symm)
def lower : lifted ≅ parity.relationAlgebra :=
  (parity.relationAlgebra.transportIso Equiv.ulift.symm).symm
def first : lifted ⟶ (projectionAction Nat).algebra := lower.hom ≫ parity.fst
def second : lifted ⟶ (projectionAction Nat).algebra := lower.hom ≫ parity.snd

theorem kernelPair : IsKernelPair parity.mkHom first second :=
  parity.isKernelPair.of_iso' lower (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [first]) (by simp [second]) (by simp) (by simp)

def internal : EquivalenceRelation first second :=
  kernelPair.equivalenceRelation parity.mkHom first second (Algebra.Pullback.isLimit second first)

example :
    (Algebra.InternalRelation.recoveryIso first second internal).inv ≫ first =
      (Algebra.InternalRelation.congruence first second internal).fst :=
  Algebra.InternalRelation.recoveryIso_inv_fst _ _ _

example :
    (Algebra.InternalRelation.recoveryIso first second internal).inv ≫ second =
      (Algebra.InternalRelation.congruence first second internal).snd :=
  Algebra.InternalRelation.recoveryIso_inv_snd _ _ _

example :
    IsPushout first second (Algebra.InternalRelation.effective first second internal).π
      (Algebra.InternalRelation.effective first second internal).π :=
  (Algebra.InternalRelation.effective first second internal).isPushout

end Relations
end

end Examples.LawvereLattices
