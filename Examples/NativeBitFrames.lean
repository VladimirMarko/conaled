import Examples.NativeBitLimits

/-! Grow an old telescope with a fitting assignment for every independent coloring. -/
namespace SquareKit.NativeBit.Reflection.Telescope
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
open DependentPairTypedClient (ctxExtend varTerm typeN)
open OpenInput (two)
variable {V W : Type}

structure Frame (V : Type) where
  ctx : Context projectionSignature V
  wf : Old (Judgment.ctx ctx)
  env : (V → Bool) → V → D
  fits : ∀ f, (prior two).Fits ctx (env f)

def empty : Frame Empty where
  ctx := .empty
  wf := DependentPairTypedClient.emptyContext
  env _ := Empty.elim
  fits _ v := v.elim

variable {G : Frame V} {H : Frame W}

/-- Typed renaming, possibly identifying names. The equation concerns
only the selected test environments. -/
structure Action (G : Frame V) (H : Frame W) where
  name : V → W
  typed : TypedSubstitution.Typed (R := DependentPairTypedClient.projectionRules)
    (H := fun _ => Empty) G.ctx H.ctx (Expr.var ∘ name)
  restrict : ∀ f, H.env f ∘ name = G.env (f ∘ name)

theorem as_rename (ρ : V → W) (a : PExpr V) :
    Expr.subst (Expr.var ∘ ρ) a = Expr.rename ρ a := by
  have h := Expr.rename_subst Expr.var ρ a
  rw [Expr.subst_id] at h
  exact h.symm

def Action.act (u : Action G H) (φ : Form projectionSignature V)
    (p : Old ⟨_, G.ctx, φ⟩) : Old ⟨_, H.ctx, φ.rename u.name⟩ := by
  have h := TypedSubstitution.substituteFullProjection false p H.ctx _ u.typed
  change Old ⟨_, H.ctx, φ.subst (Expr.var ∘ u.name)⟩ at h
  cases φ <;> simp only [Form.subst, as_rename, Form.rename] at h ⊢ <;> exact h

structure Binder (G : Frame V) where
  ty : PExpr V
  formed : Old (type G.ctx ty)
  choose : (V → Bool) → Bool → D
  accepts : ∀ f b, Has (choose f b) ((prior two).eval (G.env f) ty)

namespace Binder
variable (a : Binder G)

def push : Frame (More V) where
  ctx := G.ctx.extend a.ty
  wf := ctxExtend _ _ G.wf a.formed
  env f := Algebra.push (G.env (f ∘ Sum.inr)) (a.choose (f ∘ Sum.inr) (f (.inl 0)))
  fits _ := (prior two).extend (G.fits _) (a.accepts _ _)

def older : Action G a.push where
  name := Sum.inr
  typed := by
    refine ⟨a.push.wf, fun v => ?_⟩
    change Old (term _ (.var (.inr v)) (Expr.subst (Expr.var ∘ Sum.inr) (G.ctx.lookup v)))
    rw [as_rename]
    exact varTerm _ (.inr v) a.push.wf
  restrict _ := rfl

theorem extends_colors (f : V → Bool) (b : Bool) :
    ∃ g, g ∘ Sum.inr = f ∧ g (.inl 0) = b ∧
      a.push.env g ∘ Sum.inr = G.env f ∧ a.push.env g (.inl 0) = a.choose f b :=
  ⟨Sum.elim (fun _ => b) f, rfl, rfl, rfl, rfl⟩

end Binder

def root (G : Frame V) : Binder G where
  ty := N
  formed := typeN _ G.wf
  choose _ b := val (.number b.toNat)
  accepts _ _ := rfl

end SquareKit.NativeBit.Reflection.Telescope
