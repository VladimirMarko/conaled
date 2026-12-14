import ProofPacket

/-! A caller checks a particular target against untrusted bytes. -/
namespace ReverseMath.Monitor.Restricted.File
open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FirstOrder

/-- Enforce canonical encoding even if a parser change admits an alias. -/
def decode (xs : Bytes) : Except Fault Report :=
  match parse xs with
  | .error e => .error e
  | .ok r => if xs = r.encode then .ok r else .error .malformed

theorem decode_iff (xs : Bytes) (r : Report) :
    decode xs = .ok r ↔ xs = r.encode := by
  constructor
  · unfold decode
    split
    · intro h; cases h
    · split
      · intro h; cases h; assumption
      · intro h; cases h
  · rintro rfl
    simp [decode, parse_encode]

def check (g : Goal) (xs : Bytes) : Except Fault (Checked g.sentence) :=
  match decode xs with
  | .error e => .error e
  | .ok r => if h : r.goal = g then .ok (h ▸ r.proof) else .error .wrongTarget

theorem check_iff (g : Goal) (xs : Bytes) :
    (∃ d, check g xs = .ok d) ↔ ∃ r : Report, xs = r.encode ∧ r.goal = g := by
  constructor
  · rintro ⟨d, hd⟩
    unfold check at hd
    split at hd
    · cases hd
    · rename_i r hr
      split at hd
      · exact ⟨r, (decode_iff _ _).mp hr, by assumption⟩
      · cases hd
  · rintro ⟨r, rfl, rfl⟩
    simp [check, (decode_iff r.encode r).mpr rfl]

/-- Bind an independently supplied serialized target, even with an arbitrary suffix. -/
theorem check_wire (g : Goal) (xs trail : Bytes) :
    (∃ d, check g xs = .ok d) ↔
      ∃ r : Report, xs = r.encode ∧ r.goal.put trail = g.put trail := by
  rw [check_iff]
  exact exists_congr fun r => and_congr_right fun _ =>
    ⟨fun h => by rw [h], fun h => (target_unique _ _ _ _ h).1⟩

theorem sound {xs : Bytes} {r : Report} (h : decode xs = .ok r) :
    xs = r.encode ∧ (Deduction.rca₀Calculus ⊢ r.goal.sentence) ∧
      ∀ (B : Model.{0}) [RCA₀ B], B.Models r.goal.sentence :=
  ⟨(decode_iff _ _).mp h, ⟨r.proof⟩, Deduction.rca₀_sound ⟨r.proof⟩⟩

/-- Witness tag two denotes a set quantifier, outside the permitted class. -/
def forbidden : F 0 1 := ∀² (⊤ : F 1 1)

theorem forbidden_invalid : ¬Deduction.rca₀Calculus.comprehension forbidden := by
  intro h
  change (𝚺⁰ 0).Mem forbidden at h
  simp only [FormulaClass.Mem] at h
  have e := h.isBounded_of_zero
  unfold forbidden at e
  cases e

end ReverseMath.Monitor.Restricted.File
