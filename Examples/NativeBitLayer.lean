import Examples.NativeBitSlots

namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics
open DependentPairTypedClient (pairRule typeN)
variable {V : Type} (G : Scope V)

/-- A chosen declaration value is determined by the word at its index.
A variable of the same type retains its own name. -/
def normal (w : Word) : Option V → PExpr V
  | some v => .var v
  | none => G.atBase (t (match w with
      | .successor u => u.expression
      | _ => w.expression))

def color (f : V → Bool) : Option V → Bool
  | some v => f v
  | none => false

structure Payload where
  raw : PExpr V
  key : Index
  origin : Option V
  typed : Old (term G.ctx raw (B (G.atBase key.raw)))
  law : Old (termEq G.ctx raw (normal G key.nf origin) (B (G.atBase key.raw)))
  value : ∀ f, (prior two).eval (G.env f) raw =
    val (.number (paint (code key.nf) (color f origin)))

namespace Payload

def chosen (x : Index) : Payload G where
  raw := G.atBase (t x.raw)
  key := x.step
  origin := none
  typed := by
    have h := G.lift (.term _ _) (Reflection.Payload.chosen x).typed
    simp only [Form.rename, B, DependentPairDeclarations.Terms.rename_B] at h
    exact h
  law := by
    have h := G.lift (.termEq _ _ _) (Reflection.Payload.chosen x).law
    simp only [Form.rename, B, DependentPairDeclarations.Terms.rename_B] at h
    exact h
  value f := by
    rw [Scope.atBase, Contextual.Algebra.rename, G.root, eval_t, reads_index]
    rfl

variable {G}

def input (u : Slot G) : Payload G where
  raw := .var u.name
  key := u.key
  origin := some u.name
  typed := u.typed
  law := refl u.typed
  value := u.value

variable (p : Payload G)

def components : ∀ i, Old ((ProjectionRule.components G.ctx N familyB
    (G.atBase p.key.raw) p.raw).get i) := by
  refine Fin.cases G.wf (Fin.cases (typeN _ G.wf) (Fin.cases (familyWF G)
    (Fin.cases (G.typed p.key) (Fin.cases ?_ fun i => Fin.elim0 i))))
  change Old (term _ _ (Elimination.instantiate familyB (G.atBase p.key.raw)))
  simpa [Elimination.instantiate, familyB, B, Expr.subst] using p.typed

def pair := Projection.pair N familyB (G.atBase p.key.raw) p.raw

def packed : Old (term G.ctx p.pair (Projection.P N familyB)) :=
  pairRule (.pair G.ctx N familyB _ _) p.components

def arguments : ∀ i, Old ((ProjectionRule.argument G.ctx N familyB p.pair).get i) :=
  Fin.cases G.wf (Fin.cases (typeN _ G.wf) (Fin.cases (familyWF G)
    (Fin.cases p.packed fun i => Fin.elim0 i)))

def firstLaw : Old (termEq G.ctx (Projection.fst N familyB p.pair) (G.atBase p.key.raw) N) :=
  pairRule (.firstBeta G.ctx N familyB _ _) p.components

def secondLaw : Old (termEq G.ctx (Projection.snd N familyB p.pair) p.raw
    (B (G.atBase p.key.raw))) := by
  have h := pairRule (.secondBeta G.ctx N familyB (G.atBase p.key.raw) p.raw) p.components
  simpa [pair, ProjectionRule.schema, Elimination.instantiate, familyB, B, Expr.subst] using h

def layer : Payload G where
  raw := Projection.snd N familyB p.pair
  key := p.key
  origin := p.origin
  typed := by
    have h := pairRule (.second G.ctx N familyB p.pair) p.arguments
    apply convertTerm _ (family G p.firstLaw)
    change Old (term G.ctx _ (Elimination.instantiate familyB (Projection.fst N familyB p.pair))) at h
    simpa [Elimination.instantiate, familyB, B, Expr.subst] using h
  law := chain p.secondLaw p.law
  value f := (prior_valid two (fun _ h => h.elim) p.secondLaw _ (G.fits f)).2.trans (p.value f)

end Payload
end SquareKit.NativeBit.Reflection.OpenInput
