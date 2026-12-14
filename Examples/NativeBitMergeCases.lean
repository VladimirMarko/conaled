import Examples.NativeBitActions

/-! Merge payloads, then roots. Lift a merge below a changing family. -/
namespace SquareKit.NativeBit.Reflection.Telescope
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual Judgment
open DependentPairTheoryTransport Semantics

namespace Trial

/- x : N, a : B(s x), y : N, b : B(fst (s x, a)). -/
def x := Key.fresh empty
def a := Item.fresh x.step
def y := Key.fresh x.step.fiber.push
def yFrame := (root x.step.fiber.push).push
def earlier : Item yFrame := a.map (root _).older
def b := Item.fresh earlier.project
def kept := earlier.map earlier.project.fiber.older
def oldX := x.map x.step.fiber.older
def liftedX := oldX.map (root _).older

/-- Identify y with x, keeping the intervening payload in scope. -/
def collapseIndex := (root x.step.fiber.push).merge (.inr (.inl 0)) oldX.typed (fun _ => rfl)
def distinct := Query.equal liftedX y

example : distinct.check = false := rfl
example : (distinct.map collapseIndex).check = true := rfl

/-- Identify b with a by converting along the first projection law. -/
def collapsePayload := earlier.project.fiber.merge (.inr (.inl 0))
  (convertTerm earlier.typed (congrB _ (reverse earlier.firstLaw))) (fun _ => rfl)

def rival := Query.same kept b kept.project
example : rival.check = false := rfl
example : (rival.map collapsePayload).check = true := rfl

def afterMerge : Old (rival.map collapsePayload).claim :=
  (rival.map collapsePayload).certify rfl

theorem before_merge : ¬ Nonempty (After rival.claim) := by
  rw [← rival.exact_check]
  decide

def exactBeta := Query.same b.unpack b kept.project
def proof : Old exactBeta.claim := exactBeta.certify rfl
def transport : Old ⟨_, yFrame.ctx, exactBeta.form.subst (Expr.var ∘ collapsePayload.name)⟩ :=
  exactBeta.specialize proof yFrame.ctx _ collapsePayload.typed

def both := collapsePayload.comp collapseIndex

def other := Query.member b (y.step.map earlier.project.fiber.older)

example : other.check = false := rfl
example : (other.map collapsePayload).check = false := rfl
example : (other.map both).check = true := rfl
example : (rival.map both).check = true := rfl
example : (exactBeta.map both).check = true := Query.forward both _ rfl

/-- The entire unreduced family and the term are reindexed together. -/
def replay : Old (exactBeta.map both).claim :=
  (exactBeta.map both).recover (retain source (by
    unfold Query.claim
    rw [Query.map_form]
    exact both.act _ proof))

/-- Replace y by x under c : B(s y). The lifted action fixes c. -/
def under := collapseIndex.lift y.step.fiber
def weakened := distinct.map y.step.fiber.older
example : weakened.check = false := rfl
example : (weakened.map under).check = true := rfl

def newSlot := Item.fresh y.step
def underType := Query.member newSlot (liftedX.step.map y.step.fiber.older)
example : underType.check = false := rfl
example : (underType.map under).check = true := rfl

def ordinary := Query.same newSlot (Item.chosen (y.map y.step.fiber.older)) newSlot.project
example : ordinary.check = false := rfl
example : (ordinary.map under).check = false := rfl

end Trial

end SquareKit.NativeBit.Reflection.Telescope
