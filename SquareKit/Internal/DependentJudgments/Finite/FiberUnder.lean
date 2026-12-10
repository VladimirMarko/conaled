import SquareKit.Internal.DependentJudgments.Finite.Fibers

/-! Proposition-valued fibers of injective maps into substituted finite families. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.FiberUnder
open SquareKit.Internal.DependentJudgments Finite.Fiber
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Finite.Judgment V)} {Γ Δ A n e i d σ : Finite.Expression V}
def bodyProposition (hA : Finite.Fiber.Ty (Ω := Ω) Δ A)
    (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) (hs : Finite.Fiber.Sub (Ω := Ω) Δ Γ σ)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Δ A) (Finite.Fiber.subTy (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) (Finite.Fiber.weaken Δ A)) e)
    (hi : Finite.Fiber.Tm (Ω := Ω) Δ (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) i) :
    Finite.Fiber.PropTy (Ω := Ω) (Finite.Fiber.extend Δ A) (fiberBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e i) := by
  have hEq := (finiteType hn).subComp hs hA.weaken
  exact (finiteIdentityPropositionUnder hn (hs.comp hA.weaken)
    (he.convert hEq) ((hi.substitute hA.weaken).convert hEq)).convert
      (Finite.Fiber.Equal.identity hEq.symmetric (.reflexive _) (.reflexive _))
def proposition (hA : Finite.Fiber.Ty (Ω := Ω) Δ A)
    (hn : Finite.Fiber.Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n) (hs : Finite.Fiber.Sub (Ω := Ω) Δ Γ σ)
    (he : Finite.Fiber.Tm (Ω := Ω) (Finite.Fiber.extend Δ A) (Finite.Fiber.subTy (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) (Finite.Fiber.weaken Δ A)) e)
    (hi : Finite.Fiber.Tm (Ω := Ω) Δ (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) i)
    (hinj : Finite.Fiber.Tm (Ω := Ω) (injectivityContext Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e)
      (injectivityBody Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e) d) :
    Finite.Fiber.PropTy (Ω := Ω) Δ (fiber Δ A (Finite.Fiber.subTy (Finite.Syntax.fiber n) σ) e i) := by
  have hC := (finiteType hn).substitute hs
  have hB := fiberBodyType hA hC he hi
  have hF := fiberType hA hC he hi
  have hbase := fiberBaseSub hA hC he hi
  have hl := fiberLiftSub hA hC he hi
  have hSigma := sigmaSub hA hB hbase
  have hPropB := bodyProposition hA hn hs he hi
  have hOpen := propositionOpen (propositionSub hPropB hl)
  have result := fiberPairwise hA hC he hi hinj hSigma hOpen
  exact recognize hF (pairwiseAbstract hF result.2)
end SquareKit.Internal.DependentJudgments.Finite.FiberUnder
