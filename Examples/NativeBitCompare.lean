import SquareKit.DependentTemplateSemantics
import Examples.NativeBitLayer

namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
open Request (matchesIndex matches_iff)

variable {V : Type} {G : Scope V}

structure Target (G : Scope V) where
  raw : PExpr V
  index : Index
  law : Old (termEq G.ctx raw (G.atBase index.raw) N)

def Target.base (G : Scope V) (x : Index) : Target G :=
  ⟨_, x, refl (G.typed x)⟩

def Payload.project (p : Payload G) : Target G :=
  ⟨_, p.key, p.firstLaw⟩

theorem Target.read (z : Target G) (f : V → Bool) :
    (prior two).eval (G.env f) z.raw = val (.number (code z.index.nf)) :=
  (prior_valid two (fun _ h => h.elim) z.law _ (G.fits f)).2.trans (G.read_at f z.index)

def Payload.cast (p : Payload G) (z : Target G) (h : p.key.nf = z.index.nf) :
    Old (typeEq G.ctx (B (G.atBase p.key.raw)) (B z.raw)) :=
  family G (chain (G.join p.key z.index h) (reverse z.law))

theorem Payload.index_eq (p : Payload G) (z : Target G) (f : V → Bool)
    (h : Has ((prior two).eval (G.env f) p.raw) ((prior two).eval (G.env f) (B z.raw))) :
    p.key.nf = z.index.nf := by
  rw [p.value, eval_B, z.read] at h
  exact separates ((shade _ _).symm.trans h.2)

theorem visible [DecidableEq V] (i j : Option V)
    (h : ∀ f, color f i = color f j) : i = j := by
  cases i with
  | none =>
    cases j with
    | none => rfl
    | some => exact Bool.false_ne_true (h fun _ => true) |>.elim
  | some x =>
    cases j with
    | none => exact Bool.false_ne_true (h fun _ => true).symm |>.elim
    | some y =>
      have p := h (fun v => decide (x = v))
      simpa [color] using p.symm

theorem inclusion : (prior two).Agreement colored.model inc :=
  ⟨colored.agrees, colored.types, colored.membership⟩

theorem source_holds {φ : Form projectionSignature V} (h : After ⟨_, G.ctx, φ⟩)
    (f : V → Bool) : (prior two).Holds (G.env f) φ :=
  ((inclusion.valid ⟨_, G.ctx, φ⟩).mp (colored.sound h)) (G.env f) (G.fits f)

variable [DecidableEq V]

theorem Payload.related (p q : Payload G) (z : Target G)
    (h : After (termEq G.ctx p.raw q.raw (B z.raw))) :
    p.key.nf = z.index.nf ∧ q.key.nf = z.index.nf ∧ p.origin = q.origin := by
  have h' := source_holds (G := G) h (fun _ => false)
  have eq : (prior two).eval _ p.raw = (prior two).eval _ q.raw := h'.2
  refine ⟨p.index_eq z _ h'.1, q.index_eq z _ (eq ▸ h'.1), visible _ _ ?_⟩
  intro f
  have e : (prior two).eval (G.env f) p.raw = (prior two).eval (G.env f) q.raw :=
    (source_holds (G := G) h f).2
  rw [p.value, q.value] at e
  have a := congrArg (fun d => num d % 2) e
  change paint _ (color f p.origin) % 2 = paint _ (color f q.origin) % 2 at a
  rw [tint, tint] at a
  revert a
  cases color f p.origin <;> cases color f q.origin <;> decide

end SquareKit.NativeBit.Reflection.OpenInput
