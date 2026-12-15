import Kit

namespace SingleDraw
open SquareKit.Author OpenFold.Checked

def checkedPair (S : Binding) (a : ActionOn S Command) (b : Handlers S)
    (h : ∀ s, Condition S a b s) : Kit S := ⟨a,b,h⟩

def combine (S U : Binding) (p : Kit S) (q : Kit U) : Kit (join S U) := p.extend q

def embed (S U : Binding) (V : Type) (t : Raw S V) := (inclusion S U).act t

def Keeps (S U : Binding) (p : Kit S) (q : Kit U) (t : Raw S Bool) : Prop :=
  assemble (join S U) (combine S U p q).code (embed S U Bool t) = assemble S p.code t

theorem keeps (S U : Binding) (p : Kit S) (q : Kit U) (t : Raw S Bool) : Keeps S U p q t :=
  preserve p q t

end SingleDraw
