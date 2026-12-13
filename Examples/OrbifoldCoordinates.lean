import Applications.Orbifolds.ModularLine
import Applications.Orbifolds.IntegralAffine
import Examples.SmoothActionGroupoid

/-! The linear label need not be faithful or attainable. -/
noncomputable section
set_option autoImplicit false
set_option warningAsError true

namespace Examples.OrbifoldCoordinates
open Orbifolds.Affine Orbifolds.QuarterTurn SquareKit.ManifoldRealization
attribute [local instance] SmoothManifoldAction.trivial

/-- The action of the ineffective line presentation. -/
def linear (g : C4) (x : Space 1) : Space 1 := g • x

abbrev Loop (x : Space 1) := Transporter translateInt linear x x

/-- Each of the four labels occurs with zero translation, at every point. -/
def loopEquiv (x : Space 1) : Loop x ≃ C4 where
  toFun := integralLabel linear x x
  invFun g := ⟨(0, g), by funext i; change ((0 : ℤ) : ℝ) + x i = x i; simp⟩
  left_inv _ := (integralLabel linear x x).injective rfl
  right_inv _ := rfl

theorem loop_card (x : Space 1) : Nat.card (Loop x) = 4 :=
  (Nat.card_congr (loopEquiv x)).trans card_C4

theorem distinct_loops (x : Space 1) :
    (loopEquiv x).symm quarterTurn ≠ (loopEquiv x).symm 1 :=
  (loopEquiv x).symm.injective.ne SmoothTorsors.quarterTurn_ne_one

example (x : Space 1) : Finite (Loop x) := finite_stabilizer linear x

section Bound

variable {G ι R : Type*} [Ring R] [CharZero R] {n : ℕ}
    (ρ : G → (ι → R) → (ι → R)) (x y : ι → R)

/-- A supplied label bound works without deciding membership in the image. -/
def bounded (e : G ↪ Fin n) : Transporter translateInt ρ x y ↪ Fin n :=
  (integralLabel ρ x y).trans e

example (e : G ↪ Fin n) : DecidableEq (Transporter translateInt ρ x y) :=
  (bounded ρ x y e).injective.decidableEq

end Bound

/-- On the line with sign action, reflection reaches 3/4 from 1/4 by
translation by one. The identity label would require half a unit. -/
def sign (g : ℤˣ) (x : Fin 1 → ℝ) : Fin 1 → ℝ := fun i => (g.val : ℝ) * x i

theorem reflected_only :
    let labels := Set.range (integralLabel sign (fun _ => 1 / 4) (fun _ => 3 / 4))
    (-1 : ℤˣ) ∈ labels ∧ (1 : ℤˣ) ∉ labels := by
  dsimp only
  rw [mem_range_integralLabel, mem_range_integralLabel]
  constructor
  · exact ⟨fun _ => 1, by ext; norm_num [sign]⟩
  · rintro ⟨z, hz⟩
    have he := congrFun hz 0
    norm_num [sign] at he
    have h0 : (0 : ℝ) < z 0 := by linarith
    have h1 : (z 0 : ℝ) < 1 := by linarith
    norm_cast at h0 h1
    omega

open Orbifolds.ModularLine UpperHalfPlane
open scoped MatrixGroups

/-- With period translations allowed, the central matrix fixes the
half-period. This translation is uniquely determined by the matrix. -/
theorem half_period (τ : ℍ) :
    ∃! v, period τ v + (pull (-1) τ).symm (1 / 2) = (1 / 2 : ℂ) := by
  let t := fun v z => period τ v + z
  let a := fun (g : SL(2, ℤ)) z => (pull g τ).symm z
  let e : Transporter t a (1 / 2) (1 / 2) ↪ SL(2, ℤ) :=
    labelEmbedding fun _ _ _ h => period_injective τ (add_right_cancel h)
  have h : t ![0, 1] (a (-1) (1 / 2)) = 1 / 2 := by
    have hv : (pull (-1) τ).symm (1 / 2) = -(1 / 2) :=
      (LinearEquiv.symm_apply_eq _).mpr (by rw [pull_neg_one, neg_neg])
    change period τ ![0, 1] + (pull (-1) τ).symm (1 / 2) = 1 / 2
    rw [hv]
    norm_num [period]
  refine ⟨![0, 1], h, fun v hv => ?_⟩
  exact congrArg (fun p => p.val.1)
    (e.injective (a₁ := ⟨(v, -1), hv⟩) (a₂ := ⟨(![0, 1], -1), h⟩) rfl)

end Examples.OrbifoldCoordinates
