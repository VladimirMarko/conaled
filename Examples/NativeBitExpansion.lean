import Examples.NativeBitPrior

/-! Interpret the six new operations. One proof per row covers all
typed instances and their structural closure. -/
namespace SquareKit.NativeBit.Semantics
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual

def bits := ty fun v => ∃ b, v = .bit b

def select (b y n : D) : D :=
  match b with
  | .inl (.bit true) => y
  | _ => n

abbrev Choices := Bool → Nat → Nat
def Sections (F : Family) (c : Choices) := ∀ b k, F.Accepts k (c b k)

variable (F : Family) (c : Choices)

def extra : (i : Fin 6) → (Fin (symbols.arguments i) → D) → D
  | 0, _ => bits
  | 1, _ => val (.bit false)
  | 2, _ => val (.bit true)
  | 3, a => val (.number (c false (num (a ⟨0, by decide⟩))))
  | 4, a => val (.number (c true (num (a ⟨0, by decide⟩))))
  | 5, a => select (a ⟨1, by decide⟩) (a ⟨2, by decide⟩) (a ⟨3, by decide⟩)

def expanded : Algebra (Ext source) D where
  op
    | .inl s, a => op F s a
    | .inr i, a => extra c i fun j => a j Fin.elim0
  IsType := IsType
  Has := Has

/-- Equality even on assignments that do not satisfy a typing context. -/
theorem unchanged (ρ : V → D) (e : PExpr V) :
    (expanded F c).eval ρ ((TemplateMap.addSymbols projectionSignature symbols).act e) =
      (prior F).eval ρ e := by
  induction e with
  | var => rfl
  | app s es ih =>
    change op F s (fun i xs => (expanded F c).eval (Sum.elim xs ρ)
      ((TemplateMap.addSymbols projectionSignature symbols).act (es i))) = op F s _
    congr 1
    funext i xs
    exact ih i _

theorem imported {j : Judgment projectionSignature} (d : Closed (projectionPresentation false) j) :
    (expanded F c).Valid (j.map (TemplateMap.addSymbols projectionSignature symbols)) := by
  intro ρ g
  change j.Scope → D at ρ
  have h := prior_valid F (fun _ h => h.elim) d ρ (fun v => by
    have p := g v
    change Has (ρ v) ((expanded F c).eval ρ (
      (j.context.map (TemplateMap.addSymbols projectionSignature symbols)).lookup v)) at p
    rw [Context.map_lookup, unchanged] at p
    exact p)
  change (expanded F c).Holds ρ (Judgment.mapForm _ j.form)
  cases e : j.form <;> simp only [e, Algebra.Holds, Judgment.mapForm, unchanged] at h ⊢ <;> exact h

variable {V : Type} (ρ : V → D)
abbrev Term := Raw projectionSignature

theorem extra_zero (e : Term V) :
    (expanded F c).eval (Sum.elim Fin.elim0 ρ) (zero e) = (expanded F c).eval ρ e :=
  (expanded F c).rename _ _ _

theorem eval_fiber (x : Term V) :
    (expanded F c).eval ρ (fiber source x) = F.fiber ((expanded F c).eval ρ x) :=
  congrArg F.fiber (extra_zero F c ρ x)

theorem eval_leaf (k : Term V) (b : Bool) :
    (expanded F c).eval ρ (leaf k b) =
      val (.number (c b (num ((expanded F c).eval ρ k)))) := by
  cases b <;> exact congrArg (fun x => val (.number (c _ (num x)))) (extra_zero F c ρ k)

theorem eval_branch (k b y n : Term V) :
    (expanded F c).eval ρ (branch k b y n) =
      select ((expanded F c).eval ρ b) ((expanded F c).eval ρ y) ((expanded F c).eval ρ n) := by
  change select ((expanded F c).eval (Sum.elim Fin.elim0 ρ) (zero b))
    ((expanded F c).eval (Sum.elim Fin.elim0 ρ) (zero y))
    ((expanded F c).eval (Sum.elim Fin.elim0 ρ) (zero n)) = _
  rw [extra_zero, extra_zero, extra_zero]

theorem high_low {ρ : KYN → D} (h : (expanded F c).Fits (pairCtx source) ρ) :
    Has (ρ (.inr (.inl 0))) (F.fiber (ρ (.inr (.inr (.inl 0))))) ∧
    Has (ρ (.inl 0)) (F.fiber (ρ (.inr (.inr (.inl 0))))) := by
  have y := h (.inr (.inl 0))
  have n := h (.inl 0)
  simp only [pairCtx, highCtx, Context.lookup, Algebra.rename, eval_fiber, older] at y n
  exact ⟨y, n⟩

theorem choice_valid (s : Sections F c) (b : Bool) :
    (expanded F c).Valid (assertion source (.choose b)) := by
  simp only [Algebra.Valid, assertion, Judgment.term, Algebra.Holds, eval_leaf, eval_fiber]
  intro ρ _
  exact ⟨rfl, s b _⟩

theorem selected {b y n A : D} (hb : Has b bits) (hy : Has y A) (hn : Has n A) :
    Has (select b y n) A := by
  cases b with
  | inl v =>
    obtain ⟨t, rfl⟩ := hb
    cases t
    · exact hn
    · exact hy
  | inr => contradiction

theorem test_valid : (expanded F c).Valid (assertion source .test) := by
  simp only [Algebra.Valid, assertion, Judgment.term, Algebra.Holds, eval_branch,
    eval_fiber, older, Algebra.rename]
  intro ρ g
  have h : (expanded F c).Fits (pairCtx source) (ρ ∘ Sum.inr) := by
    intro v
    have p := g (.inr v)
    simp only [flagCtx, Context.lookup, Algebra.rename] at p
    exact p
  have b := g (.inl 0)
  simp only [flagCtx, Context.lookup, Algebra.rename] at b
  exact selected b (high_low F c h).1 (high_low F c h).2

theorem compute_valid (b : Bool) : (expanded F c).Valid (assertion source (.compute b)) := by
  cases b <;> simp only [Algebra.Valid, assertion, Judgment.termEq, Algebra.Holds,
    eval_branch, eval_fiber, older, Algebra.rename, Bool.false_eq_true, ↓reduceIte] <;> intro ρ g
  · exact ⟨(high_low F c g).2, rfl⟩
  · exact ⟨(high_low F c g).1, rfl⟩

theorem valid_rows (s : Sections F c) (l : Label source) :
    (expanded F c).Valid (row source l) := by
  rcases l with d | r
  · exact imported F c d.2
  cases r with
  | bit => intro ρ _; trivial
  | value b => intro ρ _; cases b <;> exact ⟨_, rfl⟩
  | choose b => exact choice_valid F c s b
  | test => exact test_valid F c
  | compute b => exact compute_valid F c b

theorem valid (s : Sections F c) {H : Judgment (Ext source) → Type}
    (holes : ∀ j, H j → (expanded F c).Valid j)
    {j} (d : Derivation (table source) H j) : (expanded F c).Valid j :=
  (expanded F c).sound (valid_rows F c s) holes d

end SquareKit.NativeBit.Semantics
