import Examples.NativeBitKeys

/-! Retain payload origins and the unreduced dependency in both projections. -/
namespace SquareKit.NativeBit.Reflection.Telescope
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
open DependentPairTypedClient (declaration declarationCongruence varTerm pairRule)
open OpenInput (two paint color digits)
variable {V W : Type}

section
variable {G : Frame V} {H : Frame W}

def normal (w : IndexTerm V) : Option V → PExpr V
  | some v => .var v
  | none => t (match w with
      | .successor u => u.expression
      | _ => w.expression)

theorem rename_normal (ρ : V → W) (w : IndexTerm V) (o : Option V) :
    Expr.rename ρ (normal w o) = normal (renameWord ρ w) (o.map ρ) := by
  cases o with
  | some => rfl
  | none =>
    cases w <;> simp [normal, t, rename_expression, renameWord]

structure Item (G : Frame V) where
  raw : PExpr V
  key : Key G
  origin : Option V
  typed : Old (term G.ctx raw (B key.raw))
  law : Old (termEq G.ctx raw (normal key.nf origin) (B key.raw))
  value : ∀ f, (prior two).eval (G.env f) raw =
    val (.number (paint (digits f key.nf) (color f origin)))

namespace Item

def topTyped (x : Key G) : Old (term x.fiber.push.ctx (.var (.inl 0))
    (B (x.map x.fiber.older).raw)) := by
  have h := varTerm _ (.inl 0) x.fiber.push.wf
  change Old (term _ _ (Expr.rename Sum.inr (B x.raw))) at h
  simp only [B, DependentPairDeclarations.Terms.rename_B] at h
  exact h

def fresh (x : Key G) : Item x.fiber.push where
  raw := .var (.inl 0)
  key := x.map x.fiber.older
  origin := some (.inl 0)
  typed := topTyped x
  law := refl (topTyped x)
  value f := by
    change _ = val (.number (paint (digits f (renameWord Sum.inr x.nf)) _))
    rw [rename_digits]
    rfl

def chosen (x : Key G) : Item G where
  raw := t x.raw
  key := x.step
  origin := none
  typed := declaration (.t _ _) (Fin.cases G.wf (Fin.cases x.typed fun i => Fin.elim0 i))
  law := declarationCongruence (.t _ _ _)
    (Fin.cases G.wf (Fin.cases x.law (Fin.cases
      (convertTerm (declaration (.t _ _)
        (Fin.cases G.wf (Fin.cases x.word fun i => Fin.elim0 i)))
        (congrB G (reverse x.step.law))) fun i => Fin.elim0 i)))
  value f := by rw [eval_t, x.value]; rfl

variable (p : Item G)

def map (u : Action G H) : Item H where
  raw := Expr.rename u.name p.raw
  key := p.key.map u
  origin := p.origin.map u.name
  typed := by
    have h := u.act (.term _ _) p.typed
    simp [Form.rename, B] at h
    exact h
  law := by
    have h := u.act (.termEq _ _ _) p.law
    simp [Form.rename, B, rename_normal] at h
    exact h
  value f := by
    rw [Algebra.rename, u.restrict, p.value]
    change _ = val (.number (paint (digits f (renameWord u.name p.key.nf)) _))
    rw [rename_digits]
    cases p.origin <;> rfl

end Item
end

section
variable {G : Frame V}

namespace Item

variable (p : Item G)

def packet : PairAt G.ctx p.key.raw p.raw :=
  ⟨G.wf, (Key.fresh G).fiber.formed, p.key.typed, p.typed⟩

def pair := Projection.pair N familyB p.key.raw p.raw

def firstLaw : Old (termEq G.ctx (Projection.fst N familyB p.pair) p.key.raw N) :=
  p.packet.firstLaw

def project : Key G where
  raw := Projection.fst N familyB p.pair
  nf := p.key.nf
  typed := pairRule (.first _ _ _ _) p.packet.arguments
  word := p.key.word
  law := chain p.firstLaw p.key.law
  value f := (prior_valid two (fun _ h => h.elim) p.firstLaw _ (G.fits f)).2.trans (p.key.value f)

def unpack : Item G where
  raw := Projection.snd N familyB p.pair
  key := p.project
  origin := p.origin
  typed := p.packet.second
  law := convertLaw (chain p.packet.secondLaw p.law) (congrB G (reverse p.firstLaw))
  value f := (prior_valid two (fun _ h => h.elim) p.packet.secondLaw _ (G.fits f)).2.trans (p.value f)

end Item
end

end SquareKit.NativeBit.Reflection.Telescope
