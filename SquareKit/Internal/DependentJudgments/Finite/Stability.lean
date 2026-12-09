import SquareKit.Internal.DependentJudgments.Finite.Capability
import SquareKit.Internal.DependentJudgments.LocalLogic.Stability

/-! Finite operations reindex coherently; their family comparisons are derived. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SquareKit.Internal.DependentJudgments.Finite
open PathTransport.Typed
universe u
variable (M : StructuralModel.{u}) (P : Pi.Stable M) (T : Truncation.Stable M) (L : LocalLogic.Stable M T)

theorem decisionType_sub {Γ Δ : M.Context} (A : M.Family Γ) (x y : M.Section Γ A)
    (σ : M.Substitution Δ Γ) :
    M.subTy (decisionType M P.toCapability T.toCapability L.toCapability A x y) σ =
      decisionType M P.toCapability T.toCapability L.toCapability (M.subTy A σ) (M.subTm x σ) (M.subTm y σ) := by
  unfold decisionType
  have hneg : M.subTy
      (P.pi (M.identity A x y) (M.subTy (L.falseType Γ) (M.weaken Γ (M.identity A x y)))) σ =
      P.pi (M.subTy (M.identity A x y) σ)
        (M.subTy (L.falseType Δ) (M.weaken Δ (M.subTy (M.identity A x y) σ))) := by
    rw [P.pi_sub,M.subTy_comp,M.weaken_lift,←M.subTy_comp,L.false_sub]
  rw [L.join_sub,hneg]
  simp only [M.identity_sub]
  congr 1
  exact congrArg (fun Q => P.pi Q (M.subTy (L.falseType Δ) (M.weaken Δ Q))) (M.identity_sub A x y σ)

theorem decisionType_congr {Γ : M.Context} {A B : M.Family Γ}
    {x y : M.Section Γ A} {x' y' : M.Section Γ B}
    (hA : A = B) (hx : HEq x x') (hy : HEq y y') :
    decisionType M P.toCapability T.toCapability L.toCapability A x y =
      decisionType M P.toCapability T.toCapability L.toCapability B x' y' := by
  cases hA
  cases hx
  cases hy
  rfl

variable (F : Capability M P.toCapability T.toCapability L.toCapability)
theorem numeralFiber_sub {Γ Δ : M.Context} (n : Nat) (σ : M.Substitution Δ Γ)
    (h : HEq (M.subTm (F.numeral Γ n) σ) (F.numeral Δ n)) :
    M.subTy (M.fiber (F.numeral Γ n)) σ = M.fiber (F.numeral Δ n) := by
  apply (M.fiber_sub (F.numeral Γ n) σ).trans
  apply congrArg M.fiber
  exact eq_of_heq ((cast_heq _ _).trans h)

structure Stable extends Capability M P.toCapability T.toCapability L.toCapability where
  numeral_sub : ∀ {Γ Δ} (n : Nat) (σ : M.Substitution Δ Γ),
    HEq (M.subTm (numeral Γ n) σ) (numeral Δ n)
  onePoint_sub : ∀ {Γ Δ} (σ : M.Substitution Δ Γ), HEq (M.subTm (onePoint Γ) σ) (onePoint Δ)
  zeroFalse_sub : ∀ {Γ Δ} (σ : M.Substitution Δ Γ),
    HEq (M.subTm (zeroFalse Γ) (M.reindexComparison (M.fiber (numeral Γ 0)) (M.fiber (numeral Δ 0)) σ
      (numeralFiber_sub M P T L toCapability 0 σ (numeral_sub 0 σ)))) (zeroFalse Δ)
  decide_sub : ∀ {Γ Δ} (n : M.Section Γ (M.base Γ)) (x y : M.Section Γ (M.fiber n))
    (σ : M.Substitution Δ Γ)
    (n' : M.Section Δ (M.base Δ)) (x' y' : M.Section Δ (M.fiber n')),
    HEq n' (M.subTm n σ) → HEq x' (M.subTm x σ) → HEq y' (M.subTm y σ) →
    HEq (M.subTm (decide n x y) σ) (decide n' x' y')
end SquareKit.Internal.DependentJudgments.Finite
