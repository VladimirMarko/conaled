import SquareKit.Internal.DependentJudgments.Finite.EmbeddingAuthoring

/-! Predicate normalization consumes the original finite embedding witness. -/
noncomputable section
namespace SquareKit.Internal.DependentJudgments.Finite.Embedding
open GuardedTheory Finite.Fiber Finite.Fiber.Normalization
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ A n e t : Expression V}
variable (hA : Ty (Ω := Ω) Γ A) (hn : Tm (Ω := Ω) Γ (Finite.Syntax.base Γ) n)
    (he : Tm (Ω := Ω) (Fiber.extend Γ A) (Fiber.subTy (Finite.Syntax.fiber n) (Fiber.weaken Γ A)) e)
    (ht : Tm (Ω := Ω) Γ (isEmbedding Γ A (Finite.Syntax.fiber n) e) t)

/-- Recover the original domain from its finite predicate representation. -/
def normalizationReverse :
    Sub (Ω := Ω) (Fiber.extend Γ (normalDomain Γ A n e)) (Fiber.extend Γ A) (reverseMap Γ A n e) :=
  reverseMapSub hA hn he (toInjectivityTyped hA (finiteType hn) he ht)

/-- The original-domain composite computes judgmentally to the identity. -/
def normalizationReverseForward :
    Equal (Ω := Ω) (Fiber.comp (reverseMap Γ A n e) (forwardMap Γ A n e)) (Fiber.identitySub (Fiber.extend Γ A)) :=
  reverseForward hA hn he (toInjectivityTyped hA (finiteType hn) he ht)

/-- The predicate-domain composite has a source identity witness. -/
def normalizationForwardReverse : Σ q, Tm (Ω := Ω) (Fiber.extend Γ (normalDomain Γ A n e))
    (Fiber.identity (Fiber.subTy (normalDomain Γ A n e) (Fiber.weaken Γ (normalDomain Γ A n e)))
      (Fiber.subTm (Fiber.generic Γ (normalDomain Γ A n e)) (Fiber.comp (forwardMap Γ A n e) (reverseMap Γ A n e)))
      (Fiber.generic Γ (normalDomain Γ A n e))) q :=
  forwardReversePath hA hn he (toInjectivityTyped hA (finiteType hn) he ht)

end SquareKit.Internal.DependentJudgments.Finite.Embedding

namespace SquareKit.Internal.DependentJudgments.Finite.Embedding
open GuardedTheory Finite.Fiber
variable {V : Type} {Ω : List (Judgment V)}
variable {Γ Δ Θ A C e z σ τ : Expression V}

/-- Pull back the chosen original embedding term along an object-language substitution. -/
def pullbackTyped (hz : Tm (Ω := Ω) Γ (isEmbedding Γ A C e) z)
    (hs : Sub (Ω := Ω) Δ Γ σ) :
    Tm (Ω := Ω) Δ (Fiber.subTy (isEmbedding Γ A C e) σ) (Fiber.subTm z σ) :=
  hz.substitute hs

/-- The chosen term has the source substitution unit equation. -/
def pullbackIdentity (hz : Tm (Ω := Ω) Γ (isEmbedding Γ A C e) z) :
    Equal (Ω := Ω) (Fiber.subTm z (Fiber.identitySub Γ)) z := hz.subId

/-- Successive pullbacks of the chosen term have the source composition equation. -/
def pullbackComposition (hz : Tm (Ω := Ω) Γ (isEmbedding Γ A C e) z)
    (hs : Sub (Ω := Ω) Δ Γ σ) (hu : Sub (Ω := Ω) Θ Δ τ) :
    Equal (Ω := Ω) (Fiber.subTm (Fiber.subTm z σ) τ) (Fiber.subTm z (Fiber.comp σ τ)) :=
  hz.subComp hs hu

end SquareKit.Internal.DependentJudgments.Finite.Embedding
