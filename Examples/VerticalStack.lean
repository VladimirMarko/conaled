import Applications.Orbifolds.VerticalStack
import Examples.ProlongGroupoid

/-! The vertical diagram of the bundle presheaf and a constant family with isotropy. -/
noncomputable section
namespace Examples.VerticalStack
open CategoryTheory Limits SquareKit SmoothOpenSite SheafGroupoid Bundle
open Orbifolds.VerticalStack Orbifolds.ProlongGroupoid Orbifolds.QuarterTurn
open Examples.ProlongGroupoid
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "D" => SmoothOpenSite.infinitesimal
open SheafRelation
abbrev line (X : Sh) := product D X

variable (G : Operations SmoothOpenSite.topology) [G.Laws] (X : Sh)

abbrev projection : Principal G (line X) ⥤ Principal G X :=
  Bundle.restriction (parameterZero X)
abbrev constant : Principal G X ⥤ Principal G (line X) :=
  Bundle.restriction (snd D X)
abbrev projected : Principal G (line (line X)) ⥤ Principal G (line X) :=
  Bundle.restriction (SheafFunction.parameterMap D (parameterZero X))

def splitting : constant G X ⋙ projection G X ≅ 𝟭 _ := Iso.refl _

def vertical : Vertical (projected G X) (splitting G X) ≌
    CategoricalPullback (projected G X) (constant G X) :=
  comparison _ _

def twist {P : Principal G X} (u : P ≅ P) :
    Witness (projected G X) (projection G X) (constant G X) :=
  ⟨(constant G (line X)).obj ((constant G X).obj P), (constant G X).mapIso u⟩

theorem twist_normal {P : Principal G X} (u : P ≅ P) :
    Normal (projected G X) (splitting G X) (twist G X u) ↔ u.hom = 𝟙 P := by
  change u.hom ≫ 𝟙 _ = 𝟙 P ↔ _
  rw [Category.comp_id]

local notation "K" => prolonged Examples.ProlongTensor.ambient
local notation "S" => Orbifolds.ProlongTensor.T Examples.SmoothTorsors.point

def rotation : regular K center ≅ regular K center :=
  (regularFunctor K).mapIso ((asIso (loop quarterTurn)) ≪≫ (asIso (loop 1)).symm)

theorem rotation_ne : rotation.hom ≠ 𝟙 _ := by
  intro h
  apply retained
  apply congrArg
  apply (cancel_mono (inv (loop 1))).mp
  rw [IsIso.hom_inv_id]
  apply (regularFullyFaithful K).map_injective
  rw [CategoryTheory.Functor.map_id]
  exact h

theorem extra_loop :
    ¬ (ObjectProperty.ι (Normal (projected K S) (splitting K S))).EssSurj :=
  excluded _ _ (twist K S rotation) (fun h => rotation_ne ((twist_normal K S rotation).mp h))

/-- Sharp criterion at a fixed parameter. -/
theorem essSurj_iff :
    (ObjectProperty.ι (Normal (projected G X) (splitting G X))).EssSurj ↔
      ∀ (P : Principal G X) (u : P ≅ P), u.hom = 𝟙 P := by
  constructor
  · intro h P u
    apply (twist_normal G X u).mp
    by_contra bad
    exact excluded _ _ _ bad h
  · intro h
    constructor
    intro x
    have n : Normal (projected G X) (splitting G X) x :=
      h _ ((projection G X).mapIso x.cell ≪≫ (splitting G X).app _)
    exact ⟨⟨x,n⟩,⟨Iso.refl _⟩⟩

/-- Equivalent bundle categories detect exactly the same obstruction. -/
theorem transport_iff {H : Operations SmoothOpenSite.topology} [H.Laws] {Y : Sh}
    (E : Principal G X ≌ Principal H Y) :
    (ObjectProperty.ι (Normal (projected G X) (splitting G X))).EssSurj ↔
    (ObjectProperty.ι (Normal (projected H Y) (splitting H Y))).EssSurj := by
  rw [essSurj_iff,essSurj_iff]
  constructor
  · intro h P u
    apply E.inverse.map_injective
    rw [CategoryTheory.Functor.map_id]
    exact h _ (E.inverse.mapIso u)
  · intro h P u
    apply E.functor.map_injective
    rw [CategoryTheory.Functor.map_id]
    exact h _ (E.functor.mapIso u)

local notation "U" => Examples.ProlongTensor.ambient
local notation "HX" => Orbifolds.ProlongTensor.thick S

theorem moved_obstruction :
    ¬ (ObjectProperty.ι (Normal (projected U HX) (splitting U HX))).EssSurj := by
  exact extra_loop ∘ (transport_iff K S (Orbifolds.ThickDescent.comparison U S)).mpr

section Square
variable {Y : Type*}

/-- The real zero fibre of squaring stays a singleton on all ordinary parameters. -/
theorem reduced (x : Y → ℝ) (h : ∀ y, x y * x y = 0) : x = 0 := by
  funext y
  exact mul_self_eq_zero.mp (h y)

/-- Compute the fibre after applying the dual-number functor to squaring. -/
def velocities (Y : Type*) :
    (Y → ℝ) ≃ {z : Y → DualNumber ℝ // ∀ y, z y * z y = 0} where
  toFun v := ⟨fun y => ⟨0,v y⟩,by
    intro y
    apply TrivSqZeroExt.ext
    · change (0 : ℝ) * 0 = 0
      simp
    · change (0 : ℝ) • v y + MulOpposite.op (0 : ℝ) • v y = 0
      simp⟩
  invFun z y := (z.val y).snd
  left_inv _ := rfl
  right_inv z := by
    apply Subtype.ext
    funext y
    refine TrivSqZeroExt.ext ?_ rfl
    exact (mul_self_eq_zero.mp (congrArg TrivSqZeroExt.fst (z.property y))).symm

theorem missed :
    ¬ Function.Surjective (fun _ : Unit => velocities Unit 0) := by
  intro h
  obtain ⟨_,k⟩ := h (velocities Unit 1)
  exact zero_ne_one (congrFun ((velocities Unit).injective k) ())

end Square
end Examples.VerticalStack
