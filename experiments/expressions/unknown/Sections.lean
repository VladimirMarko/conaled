import Author
import Examples.NativeBitReflection
import Examples.NativeBitRetraction

namespace SquareKit.PendingIndex
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport DependentPairTypedClient DependentPairComputedTyping
open NativeBit.Semantics NativeBit.Reflection

def Payload (k : Word) (a : PExpr SingleV) :=
  Proof (term Γn a (B k.expression))

def designated (r : Word) : Payload (.successor r) (t r.expression) :=
  declaration (.t Γn r.expression)
    (Fin.cases contextN (Fin.cases (indexTyped r) (fun i => Fin.elim0 i)))

private def odd : Family where
  Accepts k _ := k % 2 = 1
  step := tagged.step
  other := tagged.other
  next _ := 0
  member _ := by simp only [tagged]; omega

theorem possible (k : Word) :
    (∃ a, Nonempty (Payload k a)) ↔ ∃ r, k = .successor r := by
  constructor
  · rintro ⟨a, ⟨d⟩⟩
    have g : (prior odd).Fits Γn (index 0) :=
      (prior odd).extend (fun v => v.elim) (show Has (val (.number 0)) natural from rfl)
    have p := prior_valid odd (fun _ h => h.elim) d _ g
    change Has ((prior odd).eval (index 0) a) ((prior odd).eval (index 0) (B k.expression)) at p
    rw [eval_B, reads_with odd rfl rfl] at p
    generalize (prior odd).eval (index 0) a = x at p
    cases x with
    | inr => contradiction
    | inl v =>
      have h : code k % 2 = 1 := p.2
      cases k with
      | successor r => exact ⟨r,rfl⟩
      | var => contradiction
      | double r => rw [code] at h; omega
  · rintro ⟨r,rfl⟩
    exact ⟨_,⟨designated r⟩⟩

theorem designated_iff (r k : Word) :
    Nonempty (Payload k (t r.expression)) ↔ k = .successor r := by
  constructor
  · rintro ⟨d⟩
    have h := old d
    change Has (read (t r.expression)) (read (B k.expression)) at h
    rw [read_t, read_B, reads, reads] at h
    exact separates (show code (.successor r) = code k from h.2).symm
  · rintro rfl
    exact ⟨designated r⟩

/-- The two local sections cannot be lifted to the declaration. -/
theorem local_only (a b : Word) :
    let k : Word := .var m
    (∃ p, Nonempty (Payload (ContextualPacket.plug k (.successor a)) p)) ∧
    (∃ p, Nonempty (Payload (ContextualPacket.plug k (.successor b)) p)) ∧
    ¬ ∃ p, Nonempty (Payload k p) :=
  ⟨⟨_, ⟨designated a⟩⟩, ⟨_, ⟨designated b⟩⟩, fun ⟨_,h⟩ => missing _ h⟩

open IndependentPacket ContextualPacket
abbrev before : Word := .double (.successor (.var m))
abbrev after : Word := .successor (.successor (.double (.var m)))

private theorem stale : ¬ Nonempty (Payload (.successor after) (t before.expression)) := by
  rw [designated_iff]
  intro h
  cases h

private theorem fixed : Nonempty (Payload (.successor after) (t after.expression)) :=
  ⟨designated after⟩

set_option autoImplicit false in
theorem same_run (a : Word) (n v : Nat) {tail} (z : StackMachine.Stack Nat tail) :
    StackMachine.run LanguagePacket.denote (machine (plug (.successor before) a) tail) ((((), n), v), z) =
    StackMachine.run LanguagePacket.denote (machine (plug (.successor after) a) tail) ((((), n), v), z) := by
  rw [execute, execute]
  simp only [key, plug, IncrementalCompositional.replace, IndexTerm.meaning,
    DependentPairTheoryModels.s, DependentPairTheoryModels.d]
  congr 2

end SquareKit.PendingIndex
