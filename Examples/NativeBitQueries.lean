import Examples.NativeBitItems

/-! Read normal forms from unrestricted proofs and construct proofs of the original claims. -/
namespace SquareKit.NativeBit.Reflection.Telescope
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
open OpenInput (two paint shade tint color visible distinguish)
variable {V W : Type}

section
variable {G : Frame V}

theorem holds {φ : Form projectionSignature V} (h : After ⟨_, G.ctx, φ⟩)
    (f : V → Bool) : (prior two).Holds (G.env f) φ :=
  ((OpenInput.inclusion.valid ⟨_, G.ctx, φ⟩).mp (OpenInput.colored.sound h)) _ (G.fits f)

variable [DecidableEq V]

theorem Key.necessary (x y : Key G) (h : After (termEq G.ctx x.raw y.raw N)) :
    x.nf = y.nf := by
  apply distinguish
  intro f
  have e : (prior two).eval (G.env f) x.raw = (prior two).eval (G.env f) y.raw :=
    (holds (G := G) h f).2
  rw [x.value, y.value] at e
  exact congrArg num e

theorem Item.necessary (p : Item G) (z : Key G)
    (h : ∀ f, Has ((prior two).eval (G.env f) p.raw) ((prior two).eval (G.env f) (B z.raw))) :
    p.key.nf = z.nf := by
  apply distinguish
  intro f
  have member := h f
  rw [p.value, eval_B, z.value] at member
  exact (shade _ _).symm.trans member.2

theorem Item.related (p q : Item G) (z : Key G) (h : After (termEq G.ctx p.raw q.raw (B z.raw))) :
    p.key.nf = z.nf ∧ q.key.nf = z.nf ∧ p.origin = q.origin := by
  have ht := holds (G := G) h
  refine ⟨p.necessary z fun f => (ht f).1, q.necessary z ?_, visible _ _ ?_⟩
  · intro f
    have eq : (prior two).eval (G.env f) p.raw = (prior two).eval (G.env f) q.raw := (ht f).2
    exact eq ▸ (ht f).1
  intro f
  have eq : (prior two).eval (G.env f) p.raw = (prior two).eval (G.env f) q.raw := (ht f).2
  rw [p.value, q.value] at eq
  have a := congrArg (fun d => num d % 2) eq
  change paint _ (color f p.origin) % 2 = paint _ (color f q.origin) % 2 at a
  rw [tint, tint] at a
  revert a
  cases color f p.origin <;> cases color f q.origin <;> decide

def Item.join (p q : Item G) (z : Key G) (l : p.key.nf = z.nf)
    (r : q.key.nf = z.nf) (o : p.origin = q.origin) :
    Old (termEq G.ctx p.raw q.raw (B z.raw)) := by
  have left := convertLaw p.law (congrB G (p.key.join z l))
  have right := convertLaw q.law (congrB G (q.key.join z r))
  rw [l, o] at left
  rw [r] at right
  exact chain left (reverse right)
end

section
variable {G : Frame V} {H : Frame W}

inductive Query (G : Frame V) where
  | equal (x y : Key G)
  | member (p : Item G) (z : Key G)
  | same (p q : Item G) (z : Key G)

namespace Query

def form : Query G → Form projectionSignature V
  | .equal x y => .termEq x.raw y.raw N
  | .member p z => .term p.raw (B z.raw)
  | .same p q z => .termEq p.raw q.raw (B z.raw)

def claim (q : Query G) : Judgment projectionSignature := ⟨_, G.ctx, q.form⟩

def map (u : Action G H) : Query G → Query H
  | .equal x y => .equal (x.map u) (y.map u)
  | .member p z => .member (p.map u) (z.map u)
  | .same p q z => .same (p.map u) (q.map u) (z.map u)

theorem map_form (u : Action G H) (q : Query G) :
    (q.map u).form = q.form.rename u.name := by
  cases q <;> simp [map, form, Form.rename, Key.map, Item.map, N, B]

def specialize (q : Query G) (p : Old q.claim) (Δ : Context projectionSignature W)
    (σ : V → PExpr W)
    (a : TypedSubstitution.Typed (R := DependentPairTypedClient.projectionRules)
      (H := fun _ => Empty) G.ctx Δ σ) :
    Old ⟨_, Δ, q.form.subst σ⟩ :=
  TypedSubstitution.substituteFullProjection false p Δ σ a

variable [DecidableEq V]

def matchWord : IndexTerm V → IndexTerm V → Bool
  | .var v, .var w => decide (v = w)
  | .successor x, .successor y | .double x, .double y => matchWord x y
  | _, _ => false

theorem match_iff (x y : IndexTerm V) : matchWord x y = true ↔ x = y := by
  induction x generalizing y <;> cases y <;> simp [matchWord, *]

def check : Query G → Bool
  | .equal x y => matchWord x.nf y.nf
  | .member p z => matchWord p.key.nf z.nf
  | .same p q z =>
    matchWord p.key.nf z.nf && matchWord q.key.nf z.nf && decide (p.origin = q.origin)

theorem necessary (r : Query G) (h : After r.claim) : r.check = true := by
  cases r with
  | equal x y => exact (match_iff _ _).mpr (x.necessary y h)
  | member p z => exact (match_iff _ _).mpr (p.necessary z (holds (G := G) (φ := .term _ _) h))
  | same p q z =>
    obtain ⟨l, r, o⟩ := p.related q z h
    simp only [check, Bool.and_eq_true, match_iff, decide_eq_true_eq]
    exact ⟨⟨l, r⟩, o⟩

def certify (r : Query G) (h : r.check = true) : Old r.claim := by
  cases r with
  | equal x y => exact x.join y ((match_iff _ _).mp h)
  | member p z => exact convertTerm p.typed (congrB G (p.key.join z ((match_iff _ _).mp h)))
  | same p q z =>
    simp only [check, Bool.and_eq_true, match_iff, decide_eq_true_eq] at h
    exact p.join q z h.1.1 h.1.2 h.2

def recover (r : Query G) (d : After r.claim) : Old r.claim := r.certify (r.necessary d)

theorem exact_check (r : Query G) : r.check = true ↔ Nonempty (After r.claim) :=
  ⟨fun h => ⟨retain source (r.certify h)⟩, fun ⟨p⟩ => r.necessary p⟩

theorem iff (r : Query G) : Nonempty (After r.claim) ↔ Nonempty (Old r.claim) :=
  ⟨Nonempty.map r.recover, Nonempty.map (retain source)⟩

end Query
end

end SquareKit.NativeBit.Reflection.Telescope
