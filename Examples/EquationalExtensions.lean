import SquareKit.Lawvere.EquationalModels
import SquareKit.Lawvere.GroupLattices
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum

/-! Adding commutativity to groups; unary periods expose strict model reduction and nonclosed unions. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Examples.EquationalExtensions
open SquareKit.Lawvere SquareKit.Lawvere.Operations CategoryTheory

namespace Groups
abbrev O := SquareKit.Lawvere.Groups.operations

def mulWord : O.Op 2 := FreeGroup.of 0 * FreeGroup.of 1
def reversedWord : O.Op 2 := FreeGroup.of 1 * FreeGroup.of 0
def commutative : Extension O := Extension.generated mulWord reversedWord

def abelianTheory := commutative.quotient.theory
def abelianProjection : Hom O.theory abelianTheory := commutative.theoryProjection

theorem native_satisfies_iff (G : Type) [Group G] :
    commutative.Satisfies (SquareKit.Lawvere.Groups.algebra G) ↔ ∀ x y : G, x * y = y * x := by
  rw [commutative, Extension.satisfies_generated]
  change (∀ x : Fin 2 → G, FreeGroup.lift x mulWord = FreeGroup.lift x reversedWord) ↔ _
  simp only [mulWord, reversedWord, map_mul, FreeGroup.lift_apply_of]
  constructor
  · intro h x y; exact h ![x, y]
  · intro h x; exact h (x 0) (x 1)

/-- Every ordinary commutative group lifts to the quotient, using general descent. -/
def abelianModel (G : Type) [CommGroup G] : Model abelianTheory (Type) :=
  (commutative.descend (SquareKit.Lawvere.Groups.algebra G)
    ((native_satisfies_iff G).2 (fun x y => mul_comm x y))).model

/-- The quotient retains all natural transformations between satisfying group models. -/
def modelsEquivalence : Model abelianTheory (Type) ≌ commutative.SatisfyingModel :=
  commutative.modelEquivalence

theorem permutation_rejected :
    ¬ commutative.Satisfies (SquareKit.Lawvere.Groups.algebra (Equiv.Perm (Fin 3))) := by
  intro h
  have he := (native_satisfies_iff _).1 h
    (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (1 : Fin 3) 2)
  have hn : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap (1 : Fin 3) 2) ≠
      (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) := by decide
  exact hn he

/-- Adding commutativity strictly removes models of the original group theory. -/
theorem models_strict : commutative.models ⊂ (⊥ : Extension O).models := by
  refine ⟨(Extension.le_iff_models _ _).1 bot_le, ?_⟩
  intro h
  let A := SquareKit.Lawvere.Groups.algebra (Equiv.Perm (Fin 3))
  have hA : (⊥ : Extension O).Satisfies A := by
    intro n s t hr x
    exact congrArg (fun q => A.act q x) ((Extension.bot_rel s t).1 hr)
  exact permutation_rejected ((commutative.algebra_model_satisfies A).1
    (h (((⊥ : Extension O).algebra_model_satisfies A).2 hA)))

/-- Zero-variable group equations are included: every group has a constant. -/
example : Nonempty (commutative.freeQuotient 0).Carrier :=
  ⟨(commutative.freeCongruence 0).mkHom.toFun (1 : FreeGroup (Fin 0))⟩
end Groups

namespace Unary
/-- Terms in one unary operation are iteration counts with a selected variable. -/
def O : Operations where
  Op n := Nat × Fin n
  var i := (0, i)
  subst t σ := (t.1 + (σ t.2).1, (σ t.2).2)
  var_subst _ _ := by simp
  subst_var _ := by simp
  subst_assoc _ _ _ := by simp [Nat.add_assoc]

def word (k : Nat) : O.Op 1 := (k, 0)
def period (k : Nat) : Extension O := Extension.generated (word k) (word 0)

/-- A finite cycle is a model of the unary clone. -/
abbrev cycle (k : Nat) : O.Algebra where
  Carrier := ZMod k
  act t x := (t.1 : ZMod k) + x t.2
  var_act _ _ := by simp [O]
  subst_act _ _ _ := by simp [O, Nat.cast_add, add_assoc]

theorem cycle_satisfies (k : Nat) : (period k).Satisfies (cycle k) := by
  rw [period, Extension.satisfies_generated]
  intro x
  simp [cycle, word]

/-- The periods two and three jointly force the unary operation to be the identity. -/
theorem join_identity : (period 2 ⊔ period 3).Rel (word 1) (word 0) := by
  let c := period 2 ⊔ period 3
  have h2 : c.Rel (word 2) (word 0) :=
    (le_sup_left : period 2 ≤ c) 1 (Extension.generating_rel _ _)
  have h3 : c.Rel (word 3) (word 0) :=
    (le_sup_right : period 3 ≤ c) 1 (Extension.generating_rel _ _)
  have h42 : c.Rel (word 4) (word 2) :=
    c.subst h2 (fun _ => (c.setoid 1).refl (word 2))
  have h41 : c.Rel (word 4) (word 1) :=
    c.subst h3 (fun _ => (c.setoid 1).refl (word 1))
  exact (c.setoid 1).trans ((c.setoid 1).symm h41) ((c.setoid 1).trans h42 h2)

theorem not_period_two_identity : ¬ (period 2).Rel (word 1) (word 0) := by
  intro h
  have he := cycle_satisfies 2 1 (word 1) (word 0) h (fun _ => 0)
  change (1 : ZMod 2) + 0 = 0 + 0 at he
  norm_num at he

theorem not_period_three_identity : ¬ (period 3).Rel (word 1) (word 0) := by
  intro h
  have he := cycle_satisfies 3 1 (word 1) (word 0) h (fun _ => 0)
  change (1 : ZMod 3) + 0 = 0 + 0 at he
  norm_num at he

/-- Their raw union misses an equation present in the lattice join. -/
theorem join_not_raw_union :
    (period 2 ⊔ period 3).Rel (word 1) (word 0) ∧
      ¬ ((period 2).Rel (word 1) (word 0) ∨ (period 3).Rel (word 1) (word 0)) :=
  ⟨join_identity, fun h => h.elim not_period_two_identity not_period_three_identity⟩

/-- The joint equations remove the two-cycle, which satisfies the first extension. -/
theorem join_rejects_cycle : ¬ (period 2 ⊔ period 3).Satisfies (cycle 2) := by
  intro h
  have he := h 1 (word 1) (word 0) join_identity (fun _ => 0)
  change (1 : ZMod 2) + 0 = 0 + 0 at he
  norm_num at he

theorem models_strict : (period 2 ⊔ period 3).models ⊂ (period 2).models := by
  refine ⟨(Extension.le_iff_models _ _).1 le_sup_left, ?_⟩
  intro h
  exact join_rejects_cycle (((period 2 ⊔ period 3).algebra_model_satisfies (cycle 2)).1
    (h (((period 2).algebra_model_satisfies (cycle 2)).2 (cycle_satisfies 2))))

/-- With no nullary operations, the empty carrier remains a valid model. -/
def empty : O.Algebra where
  Carrier := PEmpty
  act t x := x t.2
  var_act _ _ := rfl
  subst_act _ _ _ := rfl

theorem empty_satisfies (c : Extension O) : c.Satisfies empty := by
  intro _ s _ _ x
  exact (x s.2).elim

example : IsEmpty (Extension.free O 0).Carrier := by
  exact ⟨fun t => Fin.elim0 t.2⟩

/-- Completeness at arity zero has no artificial nonempty-carrier premise. -/
example (c : Extension O) (s t : O.Op 0) : c.Rel s t ↔
    ∀ A : O.Algebra.{0,0}, c.Satisfies A → ∀ x, A.act s x = A.act t x := c.complete s t
end Unary

namespace Constants
/-- A theory with two constants supplies a nonvacuous zero-variable separation check. -/
def O : Operations where
  Op n := Fin n ⊕ Bool
  var := Sum.inl
  subst t σ := t.elim σ Sum.inr
  var_subst _ _ := rfl
  subst_var t := by cases t <;> rfl
  subst_assoc t _ _ := by cases t <;> rfl

def left : O.Op 0 := Sum.inr false
def right : O.Op 0 := Sum.inr true

/-- The quotient-free-model completeness witness also separates distinct constants. -/
theorem zero_separation :
    ¬ (Extension.freeQuotient (⊥ : Extension O) 0).act left Fin.elim0 =
      (Extension.freeQuotient (⊥ : Extension O) 0).act right Fin.elim0 := by
  intro h
  have hr := ((⊥ : Extension O).freeQuotient_separates left right).1 (by
    convert h using 1 <;> congr 1 <;> funext i <;> exact Fin.elim0 i)
  have he := (Extension.bot_rel left right).1 hr
  cases he

/-- Nullary operations prevent an empty carrier; there is no blanket nonempty axiom. -/
theorem carrier_nonempty (A : O.Algebra) : Nonempty A.Carrier :=
  ⟨A.act left Fin.elim0⟩
end Constants

end Examples.EquationalExtensions
