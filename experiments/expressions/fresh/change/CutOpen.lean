import Alternative

namespace CutOpen
open Alternative Starter

def inspectY (failure : Term (Unit ⊕ Input)) : Term Input :=
  .cut (.var .y) failure (.var (.inl .before))

def subjectFirst := inspectY (.cat (.var (.inl ())) (.var (.inr .x)))
def outerFirst := inspectY (.cat (.var (.inr .x)) (.var (.inl ())))

def applyTo (a : Term Input) := emit a (push ∘ valuation ([true],[false])) []

theorem both :
    applyTo subjectFirst = [false,true] ∧ applyTo outerFirst = [true,false] :=
  ⟨agreement subjectFirst _, agreement outerFirst _⟩

theorem separate : applyTo subjectFirst ≠ applyTo outerFirst := by
  rw [both.1, both.2]
  decide

#print axioms separate
end CutOpen
