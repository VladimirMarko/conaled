import SquareKit.Internal.DependentJudgments.Finite.FiberAuthoring

/-! Exact proposition witnesses and permitted truncation recovery for finite fibers. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Fiber
open GuardedTheory
variable {V : Type} {Ω : List (Judgment V)} {Γ A n e i d : Expression V}
def finiteFiberIsProp
    (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e)
    (hi : Tm (Ω := Ω) Γ (Finite.Syntax.fiber n) i)
    (hinj : Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e)
      (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    Σ t, Tm (Ω := Ω) Γ (isPropType Γ (fiber Γ A (Finite.Syntax.fiber n) e i)) t := by
  have hC := finiteType hn
  have hB := fiberBodyType hA hC he hi
  have hF := fiberType hA hC he hi
  have hs := fiberBaseSub hA hC he hi
  have hl := fiberLiftSub hA hC he hi
  have hSigma := sigmaSub hA hB hs
  have hPropB := finiteFiberBodyProposition hA hn he hi
  have hPropPulled := propositionSub hPropB hl
  have hOpen := propositionOpen hPropPulled
  let result := fiberPairwise hA hC he hi hinj hSigma hOpen
  exact ⟨_, pairwiseAbstract hF result.2⟩

def finiteFiberProposition
    (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e)
    (hi : Tm (Ω := Ω) Γ (Finite.Syntax.fiber n) i)
    (hinj : Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e)
      (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    PropTy (Ω := Ω) Γ (fiber Γ A (Finite.Syntax.fiber n) e i) :=
  recognize (fiberType hA (finiteType hn) he hi) (finiteFiberIsProp hA hn he hi hinj).2

def finiteFiberRecovery
    (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy (Finite.Syntax.fiber n) (weaken Γ A)) e)
    (hi : Tm (Ω := Ω) Γ (Finite.Syntax.fiber n) i)
    (hinj : Tm (Ω := Ω) (injectivityContext Γ A (Finite.Syntax.fiber n) e)
      (injectivityBody Γ A (Finite.Syntax.fiber n) e) d) :
    Tm (Ω := Ω) (extend Γ (trunc (fiber Γ A (Finite.Syntax.fiber n) e i)))
      (subTy (fiber Γ A (Finite.Syntax.fiber n) e i)
        (weaken Γ (trunc (fiber Γ A (Finite.Syntax.fiber n) e i))))
      (eliminate (fiber Γ A (Finite.Syntax.fiber n) e i)
        (fiber Γ A (Finite.Syntax.fiber n) e i) (generic Γ (fiber Γ A (Finite.Syntax.fiber n) e i))) :=
  recover (fiberType hA (finiteType hn) he hi) (finiteFiberIsProp hA hn he hi hinj).2

end SquareKit.Internal.DependentJudgments.Finite.Fiber
