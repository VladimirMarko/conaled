import Examples.NativeBitColors

namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics
open DependentPairTypedClient (structural declaration declarationCongruence ctxExtend varTerm typeN)

variable {V : Type} {G : Scope V}
variable {a b : PExpr V}

def family (G : Scope V) (e : Old (termEq G.ctx a b N)) : Old (typeEq G.ctx (B a) (B b)) :=
  declarationCongruence (.B G.ctx a b) (Fin.cases G.wf (Fin.cases e fun i => Fin.elim0 i))

def familyWF (G : Scope V) : Old (type (G.ctx.extend N) familyB) := by
  have wf := ctxExtend _ _ G.wf (typeN _ G.wf)
  have x : Old (term (G.ctx.extend N) (.var (.inl 0)) N) := by
    have p := varTerm _ (.inl 0) wf
    simp only [Context.lookup, N, DependentPairDeclarations.Terms.rename_N] at p
    exact p
  exact declaration (.B _ _) (Fin.cases wf (Fin.cases x fun i => Fin.elim0 i))

def Scope.join (G : Scope V) (x y : Index) (h : x.nf = y.nf) :
    Old (termEq G.ctx (G.atBase x.raw) (G.atBase y.raw) N) := by
  have p := G.lift (.termEq x.raw y.raw N) (x.join y h)
  simp only [Form.rename, N, DependentPairDeclarations.Terms.rename_N] at p
  exact p

structure Slot (G : Scope V) where
  name : V
  key : Index
  typed : Old (term G.ctx (.var name) (B (G.atBase key.raw)))
  value : ∀ f, G.env f name = val (.number (paint (code key.nf) (f name)))

def Slot.top (G : Scope V) (x : Index) : Slot (G.push x) where
  name := .inl 0
  key := x
  typed := by
    have h := varTerm _ (.inl 0) (G.push x).wf
    change Old (term _ _ (Expr.rename Sum.inr (B (G.atBase x.raw)))) at h
    simp only [B, DependentPairDeclarations.Terms.rename_B, Scope.atBase, Expr.rename_comp] at h
    exact h
  value _ := rfl

def Slot.older (p : Slot G) (x : Index) : Slot (G.push x) where
  name := .inr p.name
  key := p.key
  typed := by
    have h := structural (.weaken G.ctx (B (G.atBase x.raw))
      (.term (.var p.name) (B (G.atBase p.key.raw))))
      (Fin.cases G.wf (Fin.cases (G.fiber x) (Fin.cases p.typed fun i => Fin.elim0 i)))
    change Old (term _ (.var (.inr p.name))
      (Expr.rename Sum.inr (B (G.atBase p.key.raw)))) at h
    simp only [B, DependentPairDeclarations.Terms.rename_B, Scope.atBase, Expr.rename_comp] at h
    exact h
  value f := p.value (f ∘ Sum.inr)

end SquareKit.NativeBit.Reflection.OpenInput
