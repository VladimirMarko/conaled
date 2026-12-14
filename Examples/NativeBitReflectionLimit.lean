import Examples.NativeBitRetraction
import Examples.NativeBitAgreement

/-! The singleton model stops separating conclusions when an
independent variable of the same fiber type is added. -/
namespace SquareKit.NativeBit.Reflection
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics FlagPacket

abbrev more := IndependentPacket.inputs successor
abbrev extra := IndependentPacket.payload
def included (a : PExpr SingleV) : PExpr IndependentPacket.Slots := Expr.rename Sum.inr a

def independent := termEq more extra (included (t (.var m))) (included (B (s (.var m))))

/-- Every assignment in the tagged model satisfies the extra equation. -/
theorem collapse : (prior tagged).Valid independent := by
  intro ρ g
  change IndependentPacket.Slots → D at ρ
  have h := g (.inl 0)
  change Has (ρ (.inl 0)) ((prior tagged).eval ρ (included (B (s (.var m))))) at h
  change Has (ρ (.inl 0)) ((prior tagged).eval ρ (included (B (s (.var m))))) ∧
    ρ (.inl 0) = (prior tagged).eval ρ (included (t (.var m)))
  refine ⟨h, ?_⟩
  unfold included at h ⊢
  rw [Contextual.Algebra.rename, eval_B, eval_s] at h
  rw [Contextual.Algebra.rename, eval_t]
  cases e : ρ (.inl 0) with
  | inl v =>
    rw [e] at h
    exact congrArg val (h.1.trans (congrArg Value.number h.2))
  | inr p =>
    rw [e] at h
    contradiction

def exampleEnv : IndependentPacket.Slots → D :=
  Contextual.Algebra.push (index 0) (val (.number 0))

theorem more_fits : packetModel.Fits (more.map inc) exampleEnv := by
  unfold more IndependentPacket.inputs exampleEnv
  rw [Context.map, key_context]
  apply packetModel.extend (index_fits (withSections packet pick available) 0)
  rw [include_fiber, eval_fiber]
  exact ⟨rfl, show 0 < 1 + 2 by decide⟩

/-- The packet model admits zero at index one, where t returns one. -/
theorem refute : ¬ Nonempty (After independent) := by
  rintro ⟨d⟩
  have h := (withSections packet pick available).sound d exampleEnv more_fits
  have p : packetModel.eval exampleEnv (inc.act extra) =
      packetModel.eval exampleEnv (inc.act (included (t (.var m)))) := h.2
  have rhs : packetModel.eval exampleEnv (inc.act (included (t (.var m)))) = val (.number 1) := by
    refine (unchanged packet pick exampleEnv _).trans ?_
    rw [included, Contextual.Algebra.rename, eval_t]
    rfl
  have h01 : 0 = (1 : Nat) := congrArg num (p.trans rhs)
  contradiction

end SquareKit.NativeBit.Reflection
