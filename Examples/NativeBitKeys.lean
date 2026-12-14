import Examples.NativeBitFrames

/-! Checked indices over any of the earlier roots. A key may itself be a projection. -/
namespace SquareKit.NativeBit.Reflection.Telescope
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
open DependentPairTypedClient (declaration declarationCongruence varTerm)
open OpenInput (two paint shade digits)
variable {V W : Type}

variable {G : Frame V} {H : Frame W}

def renameWord (ρ : V → W) : IndexTerm V → IndexTerm W
  | .var v => .var (ρ v)
  | .successor e => .successor (renameWord ρ e)
  | .double e => .double (renameWord ρ e)

theorem rename_expression (ρ : V → W) (e : IndexTerm V) :
    Expr.rename ρ e.expression = (renameWord ρ e).expression := by
  induction e <;> simp [IndexTerm.expression, renameWord, s, d, *]

theorem rename_digits (ρ : V → W) (f : W → Bool) (e : IndexTerm V) :
    digits f (renameWord ρ e) = digits (f ∘ ρ) e := by
  induction e <;> simp [renameWord, digits, *]

structure Key (G : Frame V) where
  raw : PExpr V
  nf : IndexTerm V
  typed : Old (term G.ctx raw N)
  word : Old (term G.ctx nf.expression N)
  law : Old (termEq G.ctx raw nf.expression N)
  value : ∀ f, (prior two).eval (G.env f) raw = val (.number (digits f nf))

namespace Key

def rootTyped (G : Frame V) : Old (term (root G).push.ctx (.var (.inl 0)) N) := by
  have p := varTerm _ (.inl 0) (root G).push.wf
  change Old (term _ _ (Expr.rename Sum.inr N)) at p
  simpa only [N, DependentPairDeclarations.Terms.rename_N] using p

def fresh (G : Frame V) : Key (root G).push where
  raw := .var (.inl 0)
  nf := .var (.inl 0)
  typed := rootTyped G
  word := rootTyped G
  law := refl (rootTyped G)
  value _ := rfl

variable (x : Key G)

def map (u : Action G H) : Key H where
  raw := Expr.rename u.name x.raw
  nf := renameWord u.name x.nf
  typed := by
    have h := u.act (.term _ _) x.typed
    simp [Form.rename, N] at h
    exact h
  word := by
    have h := u.act (.term _ _) x.word
    simp [Form.rename, N, rename_expression] at h
    exact h
  law := by
    have h := u.act (.termEq _ _ _) x.law
    simp [Form.rename, N, rename_expression] at h
    exact h
  value f := by rw [Algebra.rename, u.restrict, x.value, rename_digits]

def step : Key G where
  raw := s x.raw
  nf := .successor x.nf
  typed := declaration (.s _ _) (Fin.cases G.wf (Fin.cases x.typed fun i => Fin.elim0 i))
  word := declaration (.s _ _) (Fin.cases G.wf (Fin.cases x.word fun i => Fin.elim0 i))
  law := declarationCongruence (.s _ _ _)
    (Fin.cases G.wf (Fin.cases x.law fun i => Fin.elim0 i))
  value f := by rw [eval_s, x.value]; rfl

def double : Key G where
  raw := d x.raw
  nf := .double x.nf
  typed := declaration (.d _ _) (Fin.cases G.wf (Fin.cases x.typed fun i => Fin.elim0 i))
  word := declaration (.d _ _) (Fin.cases G.wf (Fin.cases x.word fun i => Fin.elim0 i))
  law := declarationCongruence (.d _ _ _)
    (Fin.cases G.wf (Fin.cases x.law fun i => Fin.elim0 i))
  value f := by rw [eval_d, x.value]; rfl

def fiber : Binder G where
  ty := B x.raw
  formed := declaration (.B _ _) (Fin.cases G.wf (Fin.cases x.typed fun i => Fin.elim0 i))
  choose f b := val (.number (paint (digits f x.nf) b))
  accepts f b := by rw [eval_B, x.value]; exact ⟨rfl, shade _ _⟩

def join (y : Key G) (e : x.nf = y.nf) : Old (termEq G.ctx x.raw y.raw N) :=
  chain x.law (by rw [e]; exact reverse y.law)

end Key

def congrB {a b : PExpr V} (G : Frame V) (e : Old (termEq G.ctx a b N)) :
    Old (typeEq G.ctx (B a) (B b)) :=
  declarationCongruence (.B G.ctx a b) (Fin.cases G.wf (Fin.cases e fun i => Fin.elim0 i))

end SquareKit.NativeBit.Reflection.Telescope
