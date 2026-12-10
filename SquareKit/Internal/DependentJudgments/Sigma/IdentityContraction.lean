import SquareKit.Internal.DependentJudgments.Sigma.HigherIdentity
import SquareKit.Internal.DependentJudgments.Sigma.FiberPathEncoding

/-! A proposition-valued source family has contractible identity types, including map-fiber paths. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Sigma.IdentityContraction
open GuardedTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ F x y d : Expression V}
abbrev center (Γ F x y d : Expression V) :=
  Sigma.pairwiseApply Γ F (identitySub Γ) x y d
def centerTyped (hx : Tm (Ω := Ω) Γ F x) (hy : Tm (Ω := Ω) Γ F y)
    (hd : Tm (Ω := Ω) (pairwiseContext Γ F) (pairwiseBody Γ F) d) :
    Tm (Ω := Ω) Γ (identity F x y) (center Γ F x y d) :=
  (Tm.pairwiseApply hx.family hx.family.context.identity
    (hx.convert hx.family.subId.symmetric) (hy.convert hx.family.subId.symmetric) hd).convert
      (Equal.identity hx.family.subId (.reflexive _) (.reflexive _))

def contraction (hx : Tm (Ω := Ω) Γ F x) (hy : Tm (Ω := Ω) Γ F y)
    (hd : Tm (Ω := Ω) (pairwiseContext Γ F) (pairwiseBody Γ F) d) :
    Σ k, Tm (Ω := Ω) (extend Γ (identity F x y))
      (pathFamily Γ (identity F x y) (center Γ F x y d)) k := by
  have hP := hx.identity hy
  have hw := hP.weaken
  have hc := centerTyped hx hy hd
  obtain ⟨d',hd'⟩ := HigherIdentity.pullOpen hx.family hw hd
  have ha := (hc.substitute hw).convert (hx.identitySub hy hw)
  have hb := hP.generic.convert (hx.identitySub hy hw)
  have out := Contractibility.identityUniqueness (hx.substitute hw) hd' (hy.substitute hw) ha hb
  exact ⟨_, out.convert (Equal.identity (hx.identitySub hy hw).symmetric (.reflexive _) (.reflexive _))⟩

namespace FiberPath
variable {A B e p : Expression V}
variable (hB : Ty (Ω := Ω) Γ B)
    (he : Tm (Ω := Ω) (extend Γ A) (subTy B (weaken Γ A)) e)
    (hx : Tm (Ω := Ω) Γ A x) (hy : Tm (Ω := Ω) Γ A y)
    (hp : Tm (Ω := Ω) Γ (FiberPathEncoding.imagePath Γ A B e x y) p)
    (hd : Tm (Ω := Ω) (pairwiseContext Γ (FiberPathEncoding.fiber Γ A B e y))
      (pairwiseBody Γ (FiberPathEncoding.fiber Γ A B e y)) d)
def data : Σ c, Tm (Ω := Ω) Γ (FiberPathEncoding.source Γ A B e x y p) c ×
    (Σ k, Tm (Ω := Ω) (extend Γ (FiberPathEncoding.source Γ A B e x y p))
      (pathFamily Γ (FiberPathEncoding.source Γ A B e x y p) c) k) :=
  ⟨_, centerTyped (FiberPathEncoding.leftTyped hB he hx hy hp) (FiberPathEncoding.rightTyped hB he hx hy) hd,
    contraction (FiberPathEncoding.leftTyped hB he hx hy hp) (FiberPathEncoding.rightTyped hB he hx hy) hd⟩
end FiberPath
end SquareKit.Internal.DependentJudgments.Sigma.IdentityContraction
