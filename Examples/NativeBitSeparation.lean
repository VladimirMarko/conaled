import Examples.NativeBitSections
import Examples.DependentPairComputedTyping

/-! A model with disjoint images for both unary symbols, and a
single admissible payload for each encoded index. -/
namespace SquareKit.NativeBit.Reflection
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments
open DependentPairTheoryTransport Semantics

abbrev Word := IndexTerm SingleV
abbrev Old := DependentPairTypedClient.Proof
abbrev Γ := DependentPairTypedClient.Γn
abbrev After (j : Judgment projectionSignature) := Proof source (j.map (includeOld source))

def tagged : Family where
  Accepts k v := v = k
  step n := 2 * n + 1
  other n := 2 * n + 2
  next n := 2 * n + 1
  member _ := rfl

def model := withSections tagged (fun _ k => k) (fun _ _ => rfl)

def code : Word → Nat
  | .var _ => 0
  | .successor e => 2 * code e + 1
  | .double e => 2 * code e + 2

theorem separates : Function.Injective code := by
  intro e
  induction e with
  | var i =>
    intro f h
    cases f with
    | var j =>
      have eq : i = j := by
        rcases i with i | i
        · rcases j with j | j
          · exact congrArg Sum.inl (Subsingleton.elim _ _)
          · exact j.elim
        · exact i.elim
      rw [eq]
    | _ => simp only [code] at h; omega
  | successor e ih =>
    intro f h
    cases f <;> simp only [code] at h
    · omega
    · exact congrArg _ (ih (by omega))
    · omega
  | double e ih =>
    intro f h
    cases f <;> simp only [code] at h
    · omega
    · omega
    · exact congrArg _ (ih (by omega))

abbrev read (e : PExpr SingleV) := (prior tagged).eval (index 0) e

theorem reads_with (F : Family) (step : F.step = tagged.step) (other : F.other = tagged.other)
    (e : Word) : (prior F).eval (index 0) e.expression = val (.number (code e)) := by
  induction e with
  | var v =>
    rcases v with i | i
    · rfl
    · exact i.elim
  | successor e ih =>
    rw [IndexTerm.expression, eval_s, ih, step]
    rfl
  | double e ih =>
    rw [IndexTerm.expression, eval_d, ih, other]
    rfl

theorem reads (e : Word) : read e.expression = val (.number (code e)) :=
  reads_with tagged rfl rfl e

theorem fits : (prior tagged).Fits Γ (index 0) :=
  (prior tagged).extend (fun v => v.elim) (show Has (val (.number 0)) natural from rfl)

theorem interpreted {φ : Form projectionSignature SingleV} (h : After ⟨_, Γ, φ⟩) :
    (prior tagged).Holds (index 0) φ := by
  have p := model.sound h (index 0) (by
    rw [show (Judgment.map (includeOld source) ⟨_, Γ, φ⟩).context =
      keyCtx source from key_context]
    exact index_fits model 0)
  change model.model.Holds (index 0) (Judgment.mapForm _ φ) at p
  cases φ <;> simp only [Contextual.Algebra.Holds, Judgment.mapForm, model.agrees] at p ⊢ <;> exact p

theorem old {φ : Form projectionSignature SingleV} (h : Old ⟨_, Γ, φ⟩) :
    (prior tagged).Holds (index 0) φ := prior_valid tagged (fun _ x => x.elim) h _ fits

end SquareKit.NativeBit.Reflection
