import ExtensionRows

namespace EditExtension
open SquareKit.GuardedTheory DocumentEdit Field
open SquareKit.GuardedTheory.OperationRelation

/-- The new operation works inside the old sequence and restoration. -/
def cutover : Program :=
  localize (sequence (inc (.add heading true))
    (splice (inc (.copy body)) (inc (.copy heading))))

theorem inner (d : Document) :
    direct cutover d = (d.1,d.1 ++ [true]) := rfl

theorem checked (d : Document) {s} (z : StackMachine.Stack Word s) :
    execute (summarize cutover) d z = ((d.1,d.1 ++ [true]),z) := target cutover d z

def bad : Edit → Program := fun e => sequence (inc e) (inc .skip)

theorem bad_action (e : Edit) : direct (bad e) = run e := previous e

example : bad .skip ≠ inc .skip := by
  intro h
  have wrong : Edit.seq .skip .skip = Edit.skip := congrArg project h
  cases wrong

def badMerge (f g : Arr Word) : Arr Word := fun d => ((f d).1,(g (f d)).2)

example : badMerge (copy body) (copy heading) marker ≠
    choose (copy body) (copy heading) marker := by decide

theorem simulation_criterion {A B : Type} (s : A → Bool → A) (t : B → Bool → B)
    (f : A → B) :
    Closed (actions s) (actions t) (Related f) ↔ ∀ a b, f (s a b) = t (f a) b := by
  refine ⟨fun h a b => ?_,extended f⟩
  have eq := h (.inl (Old.add heading b)) Fin.elim0 Fin.elim0
    (fun i => Fin.elim0 i) (a,a)
  exact congrArg Prod.fst eq

theorem all_terms {A B : Type} (s : A → Bool → A) (t : B → Bool → B) (f : A → B) :
    (∀ (V : Type) (p : Term full V) (x : V → Arr A) (y : V → Arr B),
      (∀ v, Related f (x v) (y v)) →
      Related f (p.eval (actions s) x) (p.eval (actions t) y)) ↔
        ∀ a b, f (s a b) = t (f a) b :=
  (closed_iff (A := actions s) (B := actions t) (Related f)).symm.trans
    (simulation_criterion s t f)

def changed (x : Word) (b : Bool) := snoc x (!b)

example : eval changed (inc (.add heading true)) marker ≠
    run (.add heading true) marker := by decide

example : ¬Closed (actions snoc) (actions changed) (Related id) := by
  intro h
  have wrong := (simulation_criterion snoc changed id).mp h [] true
  exact (by decide : snoc [] true ≠ changed [] true) wrong

example {r : Plan} : ∃ p, summarize p = r := ⟨_,realized r⟩

#eval withTail (summarize cutover) marker [true]
#eval withTail (summarize (realizeAll exchange)) marker [true]

end EditExtension
