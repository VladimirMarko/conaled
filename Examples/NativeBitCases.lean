import Examples.NativeBitRecover

namespace SquareKit.NativeBit.Reflection.OpenInput
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Judgment
open DependentPairTheoryTransport Semantics FlagPacket

def root := Index.word (.var m)
def single := Scope.start.push root.step
def one : Payload single := .input (Slot.top _ _)

def original := Query.same one.layer one (Target.base single root.step)

theorem original_claim : original.claim =
    termEq more (IndependentPacket.source successor) extra (B (IndependentPacket.lifted successor)) := by
  change termEq (Γ.extend (B (Expr.rename id successor.expression)))
    (IndependentPacket.source successor) extra (B (IndependentPacket.lifted successor)) = _
  rw [Expr.rename_id]
  rfl

def reconstruct (d : After (termEq more (IndependentPacket.source successor) extra
    (B (IndependentPacket.lifted successor)))) :
    Old (termEq more (IndependentPacket.source successor) extra (B (IndependentPacket.lifted successor))) := by
  rw [← original_claim] at d ⊢
  exact original.recover d

def originalType := Query.member one.layer one.project

theorem original_type : originalType.claim =
    term more (IndependentPacket.source successor) (IndependentPacket.fiber successor) := by
  change term (Γ.extend (B (Expr.rename id successor.expression)))
    (IndependentPacket.source successor)
    (B (Projection.fst N familyB (IndependentPacket.packed successor))) = _
  rw [Expr.rename_id, IndependentPacket.fiber, Elimination.instantiate, familyB,
    DependentPairDeclarations.Terms.subst_B]
  rfl

def reconstructType (d : After (term more (IndependentPacket.source successor)
    (IndependentPacket.fiber successor))) :
    Old (term more (IndependentPacket.source successor) (IndependentPacket.fiber successor)) := by
  rw [← original_type] at d ⊢
  exact originalType.recover d

def collision := Query.same one (.chosen single root) (Target.base single root.step)

theorem collision_claim : collision.claim = independent := by
  change termEq (Γ.extend (B (Expr.rename id successor.expression))) extra
    (included (t (.var m))) (B (included (s (.var m)))) = _
  simp only [Expr.rename_id, independent, included, B, DependentPairDeclarations.Terms.rename_B]
  rfl

example : collision.check = false := rfl
example : original.check = true := rfl
example : (Query.member one.layer one.project).check = true := rfl

def twoSlots := single.push root.step
def left : Payload twoSlots := .input ((Slot.top _ _).older _)
def right : Payload twoSlots := .input (Slot.top _ _)

example : (Query.same left.layer right left.project).check = false := rfl
example : (Query.same left.layer left right.project).check = true := rfl

def otherIndex := single.push root.double
def atStep : Payload otherIndex := .input ((Slot.top _ _).older _)
def atDouble : Payload otherIndex := .input (Slot.top _ _)

example : (Query.member atStep atDouble.project).check = false := rfl
example : (Query.same atStep atDouble atStep.project).check = false := rfl

end SquareKit.NativeBit.Reflection.OpenInput
