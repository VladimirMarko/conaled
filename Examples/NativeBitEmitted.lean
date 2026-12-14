import Examples.NativeBitForward

/-! Observe the output of the emitted dependent split before reading any
policy back. Compare raw and typed inputs separately. -/
namespace SquareKit.NativeBit.Semantics.Split
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual FlagPacket

variable (F : Family) (c : Choices)

theorem choices (k : Nat) (b : Bool) :
    (extended F c).eval (index k) (leaf recent b) = val (.number (c b k)) := by
  have h := translated F c (index k) (leaf recent b)
  rw [map_leaf, eval_leaf] at h
  exact h

theorem sections_iff :
    (∀ j, Proof target j → (extended F c).Valid j) ↔ Sections F c := by
  refine ⟨fun h b k => ?_, fun s _ => sound F c s (fun _ h => h.elim)⟩
  have p := h _ (Contextual.given (row := row target) (.inr (.choose b)))
  change (extended F c).Valid (assertion target (.choose b)) at p
  rw [← assertion_image, (preserves F c).valid] at p
  have g : (expanded F c).Fits (keyCtx source) (index k) :=
    (expanded F c).extend (fun v => v.elim) (show Has (val (.number k)) natural from rfl)
  have e : Has ((expanded F c).eval (index k) (leaf recent b))
      ((expanded F c).eval (index k) (fiber source recent)) := p (index k) g
  rw [eval_leaf, eval_fiber] at e
  exact e.2

theorem emitted (x : Nat) (b : Bool) (p : Policy) :
    (extended packet pick).eval (input x b) (emittedBody (older recent) recent p) =
      val (.number (pick (answer b p) (x + 1))) := by
  rw [← exact_body, translated]
  exact result x b p

theorem admitted (x : Nat) (b : Bool) (p : Policy) :
    Has ((extended packet pick).eval (input x b) (emittedBody (older recent) recent p))
      ((extended packet pick).eval (input x b) (translate.act (bodyType (older recent) recent p))) :=
  sound packet pick available (fun _ h => h.elim) (openProgram p) (input x b)
    (((preserves packet pick).fits _ _).mpr (fits x b))

theorem order (x : Nat) (b : Bool) :
    (extended packet pick).eval (input x b) (translate.act (program swapped)) ≠
      (extended packet pick).eval (input x b) (translate.act (program gate)) ∧
    (extended packet pick).eval (input x b) (translate.act (program nested)) =
      (extended packet pick).eval (input x b) (translate.act (program gate)) ∧
    translate.act (program nested) ≠ translate.act (program gate) := by
  simp only [translated]
  exact ⟨asymmetric x b, redundant x b⟩

def fixed (b : Bool) := translate.act (body (older recent) (literal b) gate (V := KY))

def fixedTyped (b : Bool) :
    Proof target (Judgment.term (inputs.map translate) (fixed b)
      (translate.act (bodyType (older recent) (literal b) gate))) :=
  NativeBit.compile (bodyTyped inputsWF openIndex (literalTyped inputsWF b) gate)

theorem eval_fixed (x : Nat) (inputBit b : Bool) :
    (extended packet pick).eval (input x inputBit) (fixed b) =
      val (.number (pick (answer b gate) (x + 1))) := by
  rw [fixed, translated]
  have h := Semantics.valid packet pick available (fun _ h => h.elim)
    (literalBeta inputsWF openIndex b gate) _ (fits x inputBit)
  refine h.2.trans ?_
  erw [eval_leaf, eval_key]
  rfl

/-- The same observer answer on two compiled open programs, both well typed
in the same context, with different results even at the same input. -/
theorem readback_insufficient (x : Nat) (inputBit : Bool) :
    readBody (fixed true) = readBody (fixed false) ∧
    (extended packet pick).eval (input x inputBit) (fixed true) ≠
      (extended packet pick).eval (input x inputBit) (fixed false) := by
  constructor
  · rw [fixed, fixed, read_body, read_body]
  · rw [eval_fixed, eval_fixed]
    simp [pick, value, answer, gate, val]

theorem projections (ρ : V → D) (A p : PExpr V) (B : PExpr (Fin 1 ⊕ V)) :
    (extended F c).eval ρ (translate.act ((includeOld source).act (Projection.fst A B p))) =
      first ((prior F).eval ρ p) ∧
    (extended F c).eval ρ (translate.act ((includeOld source).act (Projection.snd A B p))) =
      second ((prior F).eval ρ p) := by
  rw [translated, translated]
  exact ⟨(unchanged F c ρ _).trans (eval_fst F ρ A B p),
    (unchanged F c ρ _).trans (eval_snd F ρ A B p)⟩

theorem defaults {d : D} (h : ∀ x y, d ≠ val (.pair x y)) :
    first d = val (.number 0) ∧ second d = val (.number 0) ∧ mk (first d) (second d) ≠ d := by
  refine ⟨?_, ?_, (h _ _).symm⟩
  all_goals
    cases d with
    | inr => rfl
    | inl v => cases v <;> first | rfl | exact (h _ _ rfl).elim

end SquareKit.NativeBit.Semantics.Split
