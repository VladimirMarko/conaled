import Examples.NativeBitReflectionLimit
import Examples.NativeBitDetour

/-! Two colors per index suffice if we may vary the assignment. -/
namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics
open DependentPairTypedClient (structural declaration contextN ctxExtend)

def two : Family where
  Accepts k v := v / 2 = k
  step n := 2 * n + 1
  other n := 2 * n + 2
  next n := 2 * (2 * n + 1)
  member _ := by omega

def paint (k : Nat) (c : Bool) := 2 * k + c.toNat

theorem shade (k : Nat) (c : Bool) : paint k c / 2 = k := by
  cases c <;> simp [paint]; omega

theorem tint (k : Nat) (c : Bool) : paint k c % 2 = c.toNat := by
  cases c <;> simp [paint]

def colored := withSections two (fun b k => paint k b) (fun b k => shade k b)

theorem reads_index (x : Index) :
    (prior two).eval (index 0) x.raw = val (.number (code x.nf)) :=
  (prior_valid two (fun _ h => h.elim) x.law (index 0) ((prior two).extend (fun v => v.elim)
    (show Has (val (.number 0)) natural from rfl))).2.trans (reads_with two rfl rfl x.nf)

variable {V : Type}

structure Scope (V : Type) where
  ctx : Context projectionSignature V
  wf : Old (Judgment.ctx ctx)
  base : SingleV → V
  lift : ∀ φ, Old ⟨_, Γ, φ⟩ → Old ⟨_, ctx, φ.rename base⟩
  env : (V → Bool) → V → D
  fits : ∀ f, (prior two).Fits ctx (env f)
  root : ∀ f, env f ∘ base = index 0

namespace Scope

def start : Scope SingleV where
  ctx := Γ
  wf := contextN
  base := id
  lift φ p := by
    cases φ <;> simp only [Form.rename, Expr.rename_id] <;> exact p
  env _ := index 0
  fits _ := (prior two).extend (fun v => v.elim) (show Has (val (.number 0)) natural from rfl)
  root _ := rfl

variable (G : Scope V)
def atBase (e : RawIndex) := Expr.rename G.base e

theorem read_at (f : V → Bool) (x : Index) :
    (prior two).eval (G.env f) (G.atBase x.raw) = val (.number (code x.nf)) := by
  rw [atBase, Contextual.Algebra.rename, G.root]
  exact reads_index x

def typed (x : Index) : Old (term G.ctx (G.atBase x.raw) N) := by
  have h := G.lift (.term x.raw N) x.typed
  simp only [Form.rename, N, DependentPairDeclarations.Terms.rename_N] at h
  exact h

def fiber (x : Index) : Old (type G.ctx (B (G.atBase x.raw))) :=
  declaration (.B _ _) (Fin.cases G.wf (Fin.cases (G.typed x) fun i => Fin.elim0 i))

def push (x : Index) : Scope (More V) where
  ctx := G.ctx.extend (B (G.atBase x.raw))
  wf := ctxExtend _ _ G.wf (G.fiber x)
  base := Sum.inr ∘ G.base
  lift φ p := by
    have h := structural (.weaken G.ctx (B (G.atBase x.raw)) (φ.rename G.base))
      (Fin.cases G.wf (Fin.cases (G.fiber x) (Fin.cases (G.lift φ p) fun i => Fin.elim0 i)))
    change Old ⟨_, _, (φ.rename G.base).rename Sum.inr⟩ at h
    cases φ <;> simp only [Form.rename, Expr.rename_comp] at h ⊢ <;> exact h
  env f := Contextual.Algebra.push (G.env (f ∘ Sum.inr))
    (val (.number (paint (code x.nf) (f (.inl 0)))))
  fits f := by
    apply (prior two).extend (G.fits _)
    rw [eval_B, G.read_at]
    exact ⟨rfl, shade _ _⟩
  root f := G.root (f ∘ Sum.inr)

end Scope
end SquareKit.NativeBit.Reflection.OpenInput
