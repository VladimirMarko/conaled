import Examples.NativeBitSupport

/-! Record checked images by source sort. Transport a key without changing its substituted syntax. -/
namespace SquareKit.NativeBit.Reflection.Telescope.Computed
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics
variable {V W : Type} {G : Frame V} {H : Frame W}

/-- A checked original variable and its image of the same sort. -/
inductive Entry (G : Frame V) (H : Frame W) (v : V) (z : PExpr W) where
  | root (x : Key G) (raw : x.raw = .var v) (nf : x.nf = .var v)
      (y : Key H) (image : y.raw = z)
  | payload (p : Item G) (raw : p.raw = .var v) (org : p.origin = some v)
      (q : Item H) (image : q.raw = z)

/-- Coverage by checked entries is additional data beyond a typed
substitution. No relation between color assignments is required. -/
structure Images (G : Frame V) (H : Frame W) where
  raw : V → PExpr W
  typed : TypedSubstitution.Typed (R := DependentPairTypedClient.projectionRules)
    (H := fun _ => Empty) G.ctx H.ctx raw
  entry : ∀ v, Entry G H v (raw v)

def Root (G : Frame V) (v : V) := num (G.env on v) = 1

theorem rooted (x : Key G) : Root G x.nf.base := base_one _ _ (read_key x)

namespace Images
variable (u : Images G H)

/-- This map is inspected only at roots of checked words. The payload
case makes it total even when there is no distinguished index. -/
def word (v : V) : IndexTerm W :=
  match u.entry v with
  | .root _ _ _ y _ => y.nf
  | .payload _ _ _ q _ => q.key.nf

def origin : Option V → Option W
  | none => none
  | some v => match u.entry v with
    | .root _ _ _ _ _ => none
    | .payload _ _ _ q _ => q.origin

def atom (v : V) (h : Root G v) :
    { y : Key H // y.raw = u.raw v ∧ y.nf = u.word v } := by
  unfold word
  cases u.entry v with
  | root x r n y e => exact ⟨y,e,rfl⟩
  | payload p r o q e =>
    have := origin_payload p o
    unfold Root at h
    omega

def interpret (w : IndexTerm V) (h : Root G w.base) : Key H :=
  match w with
  | .var i => (u.atom i h).1
  | .successor x => (interpret x h).step
  | .double x => (interpret x h).double

theorem interpret_nf (w : IndexTerm V) (h : Root G w.base) :
    (u.interpret w h).nf = w.act u.word := by
  induction w with
  | var i => exact (u.atom _ h).2.2
  | successor x ih => exact congrArg IndexTerm.successor (ih h)
  | double x ih => exact congrArg IndexTerm.double (ih h)

theorem interpret_raw (w : IndexTerm V) (h : Root G w.base) :
    (u.interpret w h).raw = Expr.subst u.raw w.expression := by
  induction w with
  | var i => exact (u.atom _ h).2.1
  | successor x ih | double x ih =>
    simp only [interpret, Key.step, Key.double, IndexTerm.expression, ih h,
      DependentPairDeclarations.Terms.subst_s, DependentPairDeclarations.Terms.subst_d]

def act (φ : Form projectionSignature V) (p : Old ⟨_, G.ctx, φ⟩) :
    Old ⟨_, H.ctx, φ.subst u.raw⟩ :=
  TypedSubstitution.substituteFullProjection false p H.ctx u.raw u.typed

def key (x : Key G) : Key H :=
  let y := u.interpret x.nf (rooted x)
  let z := Expr.subst u.raw x.raw
  let eq : Old (termEq H.ctx z y.raw N) := by
    have h := u.act (.termEq _ _ _) x.law
    simp only [Form.subst, DependentPairDeclarations.Terms.subst_N] at h
    unfold y
    rw [interpret_raw]
    exact h
  { raw := z
    nf := y.nf
    typed := by
      have h := u.act (.term _ _) x.typed
      simp only [Form.subst, DependentPairDeclarations.Terms.subst_N] at h
      exact h
    word := y.word
    law := chain eq y.law
    value := fun f => (prior_valid OpenInput.two (fun _ h => h.elim) eq _ (H.fits f)).2.trans
      (y.value f) }

theorem key_nf (x : Key G) : (u.key x).nf = x.nf.act u.word :=
  u.interpret_nf _ _

end Images
end SquareKit.NativeBit.Reflection.Telescope.Computed
