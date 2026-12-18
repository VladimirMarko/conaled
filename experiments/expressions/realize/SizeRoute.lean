import Examples.JointChoices

/-! A budget and a reader may both constrain the same implementation. -/
set_option autoImplicit false
set_option warningAsError true
namespace Realize
open Examples.JointChoices Examples.ExecutionChoices OracleComputation Plan
open SquareKit.RelationTransport

structure Limits where
  tokens : Nat
  calls : Nat
  reader : Option Reader

def Within (l : Limits) (z : Choice) : Prop :=
  size z ≤ l.tokens ∧ callsFor z ≤ l.calls ∧ (l.reader = none ∨ l.reader = some z.val.2)

instance (l : Limits) (z : Choice) : Decidable (Within l z) := by
  unfold Within
  infer_instance

/-- No reference to a search strategy in the replay contract. -/
def Costed (z : Choice) (n cap : Nat) : Prop :=
  ∃ p, Expands (code z) p ∧ (result twice (p n)).Dom ∧
    p n ∈ requirement (fun p r => Measured p r twice) {r | r.1.length ≤ cap}

theorem budget_iff (z : Choice) (n cap : Nat) :
    Costed z n cap ↔ callsFor z ≤ cap := by
  obtain ⟨p,hp,t,hr,ht⟩ := usage z n
  constructor
  · rintro ⟨q,hq,_,budget⟩
    cases hp.unique hq
    rw [← ht]
    exact budget (t,n+2) hr
  · intro h
    have ok := (delivery twice {p n} cap).mp (by
      rintro _ rfl
      exact ⟨t,_,hr,ht.le.trans h⟩)
    exact ⟨p,hp,ok.1 _ rfl,(image_requirement _ _ _).mp ok.2 rfl⟩

theorem no_delivery (n : Nat) :
    eager n ∈ requirement (fun p r => Measured p r (fun _ => Part.none)) ∅ ∧
    ¬(result (fun _ => Part.none) (eager n)).Dom :=
  empty_safe (by simp)

def byHand : Choice := ⟨(.localAdd,.raw),rfl⟩

end Realize
