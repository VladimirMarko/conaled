import Examples.NativeBitSeparation

/-! Construct old derivations reducing computed indices and payloads
to declaration expressions. Keep the actual projection annotations. -/
namespace SquareKit.NativeBit.Reflection
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics
open DependentPairTypedClient (structural declaration contextN typeN pairRule declarationCongruence)
open DependentPairComputedTyping (familyTyped indexTyped)
abbrev RawIndex := PExpr SingleV

section
variable {V : Type} {Δ : Context projectionSignature V} {a b w A B' : PExpr V}

def refl (h : Old (term Δ a A)) : Old (termEq Δ a a A) :=
  structural (.termRefl _ _ _) (Fin.cases h fun i => Fin.elim0 i)

def reverse (h : Old (termEq Δ a b A)) : Old (termEq Δ b a A) :=
  structural (.termSymm _ _ _ _) (Fin.cases h fun i => Fin.elim0 i)

def chain (h : Old (termEq Δ a b A)) (k : Old (termEq Δ b w A)) : Old (termEq Δ a w A) :=
  structural (.termTrans _ _ _ _ _) (Fin.cases h (Fin.cases k fun i => Fin.elim0 i))

def convertTerm (h : Old (term Δ a A)) (e : Old (typeEq Δ A B')) : Old (term Δ a B') :=
  structural (.convert _ _ _ _) (Fin.cases h (Fin.cases e fun i => Fin.elim0 i))

def convertLaw (h : Old (termEq Δ a b A)) (e : Old (typeEq Δ A B')) :
    Old (termEq Δ a b B') :=
  structural (.convertEq _ _ _ _ _) (Fin.cases h (Fin.cases e fun i => Fin.elim0 i))

end

variable {a b : RawIndex}

def overB (e : Old (termEq Γ a b N)) : Old (typeEq Γ (B a) (B b)) :=
  declarationCongruence (.B Γ a b) (Fin.cases contextN (Fin.cases e fun i => Fin.elim0 i))

/-- Old typing and conversion evidence is computed by the request grammar.
An author of a request need not supply either proof. -/
structure Index where
  raw : RawIndex
  nf : Word
  typed : Old (term Γ raw N)
  law : Old (termEq Γ raw nf.expression N)

namespace Index

def word (e : Word) : Index := ⟨e.expression, e, indexTyped e, refl (indexTyped e)⟩

def step (x : Index) : Index where
  raw := s x.raw
  nf := .successor x.nf
  typed := declaration (.s Γ x.raw)
    (Fin.cases contextN (Fin.cases x.typed fun i => Fin.elim0 i))
  law := declarationCongruence (.s Γ x.raw x.nf.expression)
    (Fin.cases contextN (Fin.cases x.law fun i => Fin.elim0 i))

def double (x : Index) : Index where
  raw := d x.raw
  nf := .double x.nf
  typed := declaration (.d Γ x.raw)
    (Fin.cases contextN (Fin.cases x.typed fun i => Fin.elim0 i))
  law := declarationCongruence (.d Γ x.raw x.nf.expression)
    (Fin.cases contextN (Fin.cases x.law fun i => Fin.elim0 i))

theorem denote (x : Index) : read x.raw = val (.number (code x.nf)) :=
  (old x.law).2.trans (reads x.nf)

def join (x y : Index) (e : x.nf = y.nf) : Old (termEq Γ x.raw y.raw N) :=
  chain x.law (by rw [e]; exact reverse y.law)

end Index

structure Payload (x : Index) where
  raw : RawIndex
  typed : Old (term Γ raw (B (s x.raw)))
  law : Old (termEq Γ raw (t x.nf.expression) (B (s x.raw)))

namespace Payload

def chosen (x : Index) : Payload x where
  raw := t x.raw
  typed := declaration (.t Γ x.raw) (Fin.cases contextN (Fin.cases x.typed fun i => Fin.elim0 i))
  law := declarationCongruence (.t Γ x.raw x.nf.expression)
    (Fin.cases contextN (Fin.cases x.law (Fin.cases
      (convertTerm (declaration (.t Γ x.nf.expression)
        (Fin.cases contextN (Fin.cases (indexTyped x.nf) fun i => Fin.elim0 i)))
        (overB (reverse x.step.law))) fun i => Fin.elim0 i)))

variable {x : Index} (y : Payload x)

def components : ∀ i, Old ((ProjectionRule.components Γ N familyB (s x.raw) y.raw).get i) := by
  refine Fin.cases contextN (Fin.cases (typeN Γ contextN) (Fin.cases familyTyped
    (Fin.cases x.step.typed (Fin.cases ?_ fun i => Fin.elim0 i))))
  change Old (term Γ y.raw (Elimination.instantiate familyB (s x.raw)))
  simpa [Elimination.instantiate, familyB, B, Expr.subst] using y.typed

def pair := Projection.pair N familyB (s x.raw) y.raw

def packed : Old (term Γ y.pair (Projection.P N familyB)) :=
  pairRule (.pair Γ N familyB (s x.raw) y.raw) y.components

def arguments : ∀ i, Old ((ProjectionRule.argument Γ N familyB y.pair).get i) :=
  Fin.cases contextN (Fin.cases (typeN Γ contextN) (Fin.cases familyTyped
    (Fin.cases y.packed fun i => Fin.elim0 i)))

def fst : Index where
  raw := Projection.fst N familyB y.pair
  nf := .successor x.nf
  typed := pairRule (.first Γ N familyB y.pair) y.arguments
  law := chain (pairRule (.firstBeta Γ N familyB (s x.raw) y.raw) y.components) x.step.law

def snd : Payload x where
  raw := Projection.snd N familyB y.pair
  typed := by
    have h := pairRule (.second Γ N familyB y.pair) y.arguments
    have e := pairRule (.firstBeta Γ N familyB (s x.raw) y.raw) y.components
    apply convertTerm (A := B y.fst.raw) _ (overB e)
    change Old (term Γ _ (Elimination.instantiate familyB y.fst.raw)) at h
    simpa [Elimination.instantiate, familyB, B, Expr.subst] using h
  law := by
    refine chain ?_ y.law
    have h := pairRule (.secondBeta Γ N familyB (s x.raw) y.raw) y.components
    simpa [pair, ProjectionRule.schema, Elimination.instantiate, familyB, B, Expr.subst] using h

end Payload
end SquareKit.NativeBit.Reflection
