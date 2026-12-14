import Actions

namespace EditExtension
open SquareKit.GuardedTheory DocumentEdit Field

def summarize (p : Program) := eval addBit p start
def direct (p : Program) := eval snoc p

theorem summaries (e : Edit) : summarize (inc e) = plan e :=
  congrFun (unchanged addBit e) start

theorem previous (e : Edit) : direct (inc e) = run e :=
  unchanged snoc e

theorem classified (r : Plan) :
    (∃ e, direct (inc e) = decode r) ↔ Ordered r := by
  simp only [previous,all_inputs]

theorem mediated (p : Program) (r : Plan) (d : Document) :
    decode (eval addBit p r) d = direct p (decode r d) := by
  have h (x : Row) (b : Bool) : lookup d (addBit x b) = snoc (lookup d x) b := by
    simp [lookup,addBit,snoc]
  exact (extended (lookup d) h).eval p Empty.elim Empty.elim (fun i => nomatch i) r

theorem exact_result (p : Program) (d : Document) :
    decode (summarize p) d = direct p d := by
  rw [summarize,mediated]
  have initial : decode start d = d := by simp [decode,start,both,lookup,DocumentEdit.read]
  rw [initial]

theorem target (p : Program) (d : Document) {s} (z : StackMachine.Stack Word s) :
    execute (summarize p) d z = (direct p d,z) := by
  rw [execute_eq,exact_result]

theorem include_code (e : Edit) : lower (summarize (inc e)) = lower (plan e) :=
  congrArg lower (summaries e)

def realizeAll (p : Plan) : Program :=
  splice (inc (realize (p.1,(body,[])) (.inr rfl))) (inc (realize ((heading,[]),p.2) (.inl rfl)))

theorem realized (p : Plan) : summarize (realizeAll p) = p := by
  have left := congrArg Prod.fst ((summaries _).trans
    (plan_realize (p.1,(body,[])) (.inr rfl)))
  have right := congrArg Prod.snd ((summaries _).trans
    (plan_realize ((heading,[]),p.2) (.inl rfl)))
  exact Prod.ext left right

example : ¬∃ e, direct (inc e) = decode exchange := by
  simp only [previous]
  exact impossible

theorem proper : ¬∃ e, inc e = realizeAll exchange := by
  rintro ⟨e,h⟩
  have ord := ordered e
  rw [← summaries,h,realized] at ord
  simp [Ordered,exchange] at ord

end EditExtension
