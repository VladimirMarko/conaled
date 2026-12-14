import Examples.NativeBitSlots

/-! The same open projection laws for the single-root and many-root requests. -/
namespace SquareKit.NativeBit.Reflection
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport
open DependentPairTypedClient (pairRule typeN)

variable {V : Type} {Δ : Context projectionSignature V} {x a : PExpr V}

structure PairAt (Δ : Context projectionSignature V) (x a : PExpr V) where
  wf : Old (ctx Δ)
  family : Old (type (Δ.extend N) familyB)
  index : Old (term Δ x N)
  payload : Old (term Δ a (B x))

namespace PairAt
variable (p : PairAt Δ x a)
include p

def components : ∀ i, Old ((ProjectionRule.components Δ N familyB x a).get i) := by
  refine Fin.cases p.wf (Fin.cases (typeN _ p.wf) (Fin.cases p.family
    (Fin.cases p.index (Fin.cases ?_ fun i => Fin.elim0 i))))
  change Old (term _ _ (Elimination.instantiate familyB x))
  simpa [Elimination.instantiate, familyB, B, Expr.subst] using p.payload

def packed : Old (term Δ (Projection.pair N familyB x a) (Projection.P N familyB)) :=
  pairRule (.pair _ _ _ _ _) p.components

def arguments : ∀ i, Old ((ProjectionRule.argument Δ N familyB (Projection.pair N familyB x a)).get i) :=
  Fin.cases p.wf (Fin.cases (typeN _ p.wf) (Fin.cases p.family
    (Fin.cases p.packed fun i => Fin.elim0 i)))

def firstLaw : Old (termEq Δ (Projection.fst N familyB (Projection.pair N familyB x a)) x N) :=
  pairRule (.firstBeta _ _ _ _ _) p.components

def secondLaw : Old (termEq Δ (Projection.snd N familyB (Projection.pair N familyB x a)) a (B x)) := by
  have h := pairRule (.secondBeta Δ N familyB x a) p.components
  simpa [ProjectionRule.schema, Elimination.instantiate, familyB, B, Expr.subst] using h

def second : Old (term Δ (Projection.snd N familyB (Projection.pair N familyB x a))
    (B (Projection.fst N familyB (Projection.pair N familyB x a)))) := by
  have h := pairRule (.second Δ N familyB (Projection.pair N familyB x a)) p.arguments
  change Old (term Δ _ (Elimination.instantiate familyB _)) at h
  simpa [Elimination.instantiate, familyB, B, Expr.subst] using h

end PairAt
end SquareKit.NativeBit.Reflection
