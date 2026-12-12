import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.Data.Rat.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp

/-! Rational integration on essentially finite groupoids. -/
noncomputable section
namespace SquareKit.GroupoidIntegral
open CategoryTheory
universe u v
variable {G H : Type*} [Groupoid G] [Groupoid H]

abbrev Classes (G : Type u) [Groupoid.{v} G] := Quotient (isIsomorphicSetoid G)

def cl (x : G) : Classes G := Quotient.mk _ x

theorem cl_eq {x y : G} : cl x = cl y ↔ Nonempty (x ⟶ y) :=
  Quotient.eq.trans Groupoid.isIsomorphic_iff_nonempty_hom

/-- Weights are functions of the isomorphism class. -/
abbrev Weight (G : Type*) [Groupoid G] := Classes G → ℚ

def weight (f : G → ℚ) (h : ∀ {x y : G}, (x ⟶ y) → f x = f y) : Weight G :=
  Quotient.lift f fun _ _ ⟨e⟩ => h e.hom

def classes (F : G ⥤ H) : Classes G → Classes H :=
  Quotient.map F.obj fun _ _ ⟨e⟩ => ⟨F.mapIso e⟩

class EssentiallyFinite (G : Type*) [Groupoid G] : Prop where
  components : Finite (Classes G)
  loops : ∀ x : G, Finite (x ⟶ x)

attribute [local instance] EssentiallyFinite.components

def post {x y : G} (f : x ⟶ y) (z : G) : (z ⟶ x) ≃ (z ⟶ y) where
  toFun a := a ≫ f
  invFun a := a ≫ inv f
  left_inv a := by simp
  right_inv a := by simp

def pre {x y : G} (f : x ⟶ y) (z : G) : (y ⟶ z) ≃ (x ⟶ z) where
  toFun a := f ≫ a
  invFun a := inv f ≫ a
  left_inv a := by simp
  right_inv a := by simp

theorem finite_hom [EssentiallyFinite G] (x y : G) : Finite (x ⟶ y) := by
  by_cases h : Nonempty (x ⟶ y)
  · let _ := EssentiallyFinite.loops x
    exact Finite.of_equiv _ (post h.some x)
  · let _ : IsEmpty (x ⟶ y) := not_nonempty_iff.mp h
    infer_instance

/-- Count automorphisms as loops using the groupoid inverse. -/
def order : Weight G := weight (fun x => Nat.card (x ⟶ x)) fun {x y} f =>
  congrArg Nat.cast (Nat.card_congr ((post f x).trans (pre f y).symm))

theorem order_aut (x : G) : order (cl x) = Nat.card (Aut x) :=
  congrArg Nat.cast (Nat.card_congr ((Groupoid.isoEquivHom x x).symm.trans Aut.isoEquiv.symm))

theorem order_pos [EssentiallyFinite G] (c : Classes G) : 0 < order c := by
  induction c using Quotient.inductionOn with
  | _ x =>
    let _ := EssentiallyFinite.loops x
    let _ : Nonempty (x ⟶ x) := ⟨𝟙 x⟩
    exact Nat.cast_pos.mpr Nat.card_pos

local instance classFintype [EssentiallyFinite G] : Fintype (Classes G) := Fintype.ofFinite _

def integral [EssentiallyFinite G] (w : Weight G) : ℚ := ∑ c, w c / order c

theorem representatives [EssentiallyFinite G] (w : Weight G) (s : Classes G → G)
    (hs : ∀ c, cl (s c) = c) :
    integral w = ∑ c, w (cl (s c)) / (Nat.card (Aut (s c)) : ℚ) := by
  simp only [integral, ← order_aut, hs]

def classEquiv (e : G ≌ H) : Classes G ≃ Classes H where
  toFun := classes e.functor
  invFun := classes e.inverse
  left_inv c := Quotient.inductionOn c fun x => cl_eq.mpr ⟨e.unitIso.inv.app x⟩
  right_inv c := Quotient.inductionOn c fun x => cl_eq.mpr ⟨e.counitIso.hom.app x⟩

theorem invariant [EssentiallyFinite G] [EssentiallyFinite H] (e : G ≌ H) (w : Weight H) :
    integral (w ∘ classes e.functor) = integral w := by
  apply Fintype.sum_equiv (classEquiv e)
  intro c
  induction c using Quotient.inductionOn with
  | _ x =>
    exact congrArg (fun n : ℕ => w (cl (e.functor.obj x)) / n)
      (Nat.card_congr (e.fullyFaithfulFunctor.homEquiv (X := x) (Y := x)))

/-- The counting kernel on a groupoid is supported on the diagonal of
classes, with value the automorphism order. -/
def arrows (x : G) : Weight G :=
  weight (fun y => Nat.card (x ⟶ y)) fun f => congrArg Nat.cast (Nat.card_congr (post f x))

open Classical in
theorem arrows_eq (x : G) (c : Classes G) :
    arrows x c = if cl x = c then order c else 0 := by
  induction c using Quotient.inductionOn with
  | _ y =>
    split
    · next h =>
      exact congrArg Nat.cast (Nat.card_congr (pre (cl_eq.mp h).some y).symm)
    · next h =>
      let _ : IsEmpty (x ⟶ y) := not_nonempty_iff.mp (mt cl_eq.mpr h)
      change (Nat.card (x ⟶ y) : ℚ) = 0
      simp

variable [EssentiallyFinite G]

theorem reproduce (x : G) (w : Weight G) :
    integral (fun c => arrows x c * w c) = w (cl x) := by
  classical
  unfold integral
  dsimp only
  rw [Finset.sum_eq_single (cl x)]
  · rw [arrows_eq, ite_eq_left rfl, mul_comm, mul_div_cancel_right₀ _ (order_pos _).ne']
  · intro c _ h
    rw [arrows_eq, ite_eq_right (Ne.symm h), zero_mul, zero_div]
  · simp

theorem sum_integral {ι : Type*} [Fintype ι] (f : ι → Weight G) :
    (∑ i, integral (f i)) = integral (fun c => ∑ i, f i c) := by
  simp only [integral, div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_comm

/-- Count a finite presentation by its actual arrows into each target.
The weights on presenting objects may vary between components. -/
theorem presentation {ι : Type*} [Fintype ι] (a : ι → G) (w : Weight G) (v : ι → ℚ)
    (h : ∀ y : G, (∑ i, (Nat.card (a i ⟶ y) : ℚ) * v i) = w (cl y)) :
    integral w = ∑ i, v i := by
  calc
    _ = integral (fun c => ∑ i, arrows (a i) c * v i) := by
      congr 1
      funext c
      exact Quotient.inductionOn c fun y => (h y).symm
    _ = _ := by
      rw [← sum_integral (fun i c => arrows (a i) c * v i)]
      exact Finset.sum_congr rfl fun i _ => reproduce (a i) (fun _ => v i)

omit [EssentiallyFinite G] in
theorem finite_of_cover {ι : Type*} [Finite ι] (a : ι → G)
    (h : ∀ y, ∃ i, Nonempty (a i ⟶ y)) (l : ∀ x : G, Finite (x ⟶ x)) :
    EssentiallyFinite G where
  components := Finite.of_surjective (fun i => cl (a i)) (by
    intro c
    induction c using Quotient.inductionOn with
    | _ y =>
      obtain ⟨i, hi⟩ := h y
      exact ⟨i, cl_eq.mpr hi⟩)
  loops := l

section Action
variable (M X : Type*) [Group M] [MulAction M X] [Finite M] [Finite X]

instance : EssentiallyFinite (ActionCategory M X) :=
  finite_of_cover (ActionCategory.objEquiv M X) (fun y =>
    ⟨y.back, ⟨𝟙 y⟩⟩) (fun x =>
      Finite.of_injective (fun f : x ⟶ x => f.hom) fun _ _ h => Functor.Elements.hom_ext h)

omit [Finite X] [Finite M] in
private def incoming (y : ActionCategory M X) :
    (Σ x : X, (ActionCategory.objEquiv M X x ⟶ y)) ≃ M where
  toFun p := p.2.hom
  invFun g := ⟨g⁻¹ • y.back, Functor.Elements.homMk g (smul_inv_smul g y.back)⟩
  left_inv := by
    rintro ⟨x, ⟨g,h⟩⟩
    change M at g
    change g • x = y.back at h
    have he : g⁻¹ • y.back = x := by rw [← h, inv_smul_smul]
    subst x
    rfl
  right_inv _ := rfl

/-- In an action groupoid, each group element determines exactly one
incoming arrow at a fixed target. Their sources run through the orbit with
stabilizer multiplicity. -/
theorem action_integral [Fintype X] (w : Weight (ActionCategory M X)) :
    integral w = (1 / (Nat.card M : ℚ)) * ∑ x : X, w (cl (ActionCategory.objEquiv M X x)) := by
  rw [Finset.mul_sum]
  apply presentation (ActionCategory.objEquiv M X)
  intro y
  let a := ActionCategory.objEquiv M X
  have hsum : (∑ x : X, Nat.card (a x ⟶ y)) = Nat.card M := by
    let _ := fun x : X => finite_hom (a x) y
    exact Nat.card_sigma.symm.trans (Nat.card_congr (incoming M X y))
  calc
    _ = ∑ x : X, (Nat.card (a x ⟶ y) : ℚ) * (1 / Nat.card M * w (cl y)) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : Nonempty (a x ⟶ y)
      · rw [← cl_eq.mpr h]
      · let _ : IsEmpty (a x ⟶ y) := not_nonempty_iff.mp h
        simp [a] at *
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, hsum, ← mul_assoc,
        mul_one_div_cancel (Nat.cast_ne_zero.mpr Nat.card_pos.ne'), one_mul]

end Action
end SquareKit.GroupoidIntegral
