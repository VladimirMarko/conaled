import Examples.NativeBitCases

/-! A single binary assignment loses information. The root code is
reserved for one index variable, even with arbitrarily many payloads. -/
namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics

def constant := Payload.chosen twoSlots root

theorem single_color_fails (f : More IndependentPacket.Slots → Bool) :
    color f left.origin = color f right.origin ∨
    color f left.origin = color f constant.origin ∨
    color f right.origin = color f constant.origin := by
  generalize color f left.origin = x
  generalize color f right.origin = y
  generalize color f constant.origin = z
  cases x <;> cases y <;> cases z <;> decide

example : (Query.same left constant left.project).check = false := rfl
example : (Query.same right constant right.project).check = false := rfl

def another := Γ.extend N

def atIndex (n : Nat) : More SingleV → D :=
  Algebra.push (index 0) (val (.number n))

theorem at_fits (n : Nat) : (prior two).Fits another (atIndex n) :=
  (prior two).extend (Scope.start.fits (fun _ => false)) (show Has (val (.number n)) natural from rfl)

def sameIndex : Form projectionSignature (More SingleV) :=
  .termEq (.var (.inr m)) (.var (.inl 0)) N

example : (prior two).Holds (atIndex 0) sameIndex := ⟨rfl,rfl⟩

theorem independent_indices : ¬ Nonempty (After ⟨_, another, sameIndex⟩) := by
  rintro ⟨h⟩
  have eq := ((inclusion.valid ⟨_, another, sameIndex⟩).mp (colored.sound h)) _ (at_fits 1)
  exact Nat.zero_ne_one (congrArg num eq.2)

end SquareKit.NativeBit.Reflection.OpenInput

/-! The same operation codes can separate words on many roots by varying
each root between zero and one. This only treats the index syntax. -/
namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentPairTheoryTransport Semantics
variable {V : Type}

def digits (f : V → Bool) : IndexTerm V → Nat
  | .var v => (f v).toNat
  | .successor e => 2 * digits f e + 1
  | .double e => 2 * digits f e + 2

theorem evaluate (e : IndexTerm V) (f : V → Bool) :
    (prior two).eval (fun v => val (.number (f v).toNat)) e.expression =
      val (.number (digits f e)) := by
  induction e with
  | var => rfl
  | successor e ih =>
    rw [IndexTerm.expression, eval_s, ih]
    rfl
  | double e ih =>
    rw [IndexTerm.expression, eval_d, ih]
    rfl

theorem distinguish [DecidableEq V] (e d : IndexTerm V)
    (h : ∀ f, digits f e = digits f d) : e = d := by
  induction e generalizing d with
  | var v =>
    cases d with
    | var u =>
      have p := h (fun w => decide (v = w))
      by_cases k : v = u
      · rw [k]
      · simp [digits,k] at p
    | _ =>
      have p := h (fun _ => false)
      simp only [digits, Bool.toNat_false] at p
      omega
  | successor e ih =>
    cases d with
    | successor u =>
      exact congrArg _ (ih u fun f => by have p := h f; simp only [digits] at p; omega)
    | _ =>
      have p := h (fun _ => false)
      simp only [digits, Bool.toNat_false] at p
      omega
  | double e ih =>
    cases d with
    | double u =>
      exact congrArg _ (ih u fun f => by have p := h f; simp only [digits] at p; omega)
    | _ =>
      have p := h (fun _ => false)
      simp only [digits, Bool.toNat_false] at p
      omega

end SquareKit.NativeBit.Reflection.OpenInput
