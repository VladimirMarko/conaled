import StyleCode
import ObserveStyle

namespace Style
open FirstOrderCompiler

def relation : Relational.RelRep := ⟨Stored, Doc, fun r d => decode r = d⟩

theorem across (k : Nat) : StackMachine.Across relation (Interpretation.ident (P := Op))
    Interpretation.ident (meaning change cons (reset k)) (meaning paint mark restore) := by
  apply (StackMachine.across_iff relation (Interpretation.ident (P := Op))
    Interpretation.ident (meaning change cons (reset k)) (meaning paint mark restore)).mpr
  intro a b op x y h
  cases op with
  | setBit b =>
    change decode x = y at h
    change decode (change b x) = paint b y
    rw [← h]
    rfl
  | stamp =>
    change decode x = y at h
    change decode (cons x) = mark y
    rw [← h]
    simp [decode,cons,mark]
  | restore =>
    change decode x.1 = y.1 ∧ decode x.2 = y.2 at h
    change decode (reset k x.1 x.2) = restore y.1 y.2
    rw [← h.1,← h.2]
    rfl

def erase : Edit → Edit
  | .locally p => erase p
  | .seq p q => .seq (erase p) (erase q)
  | p => p

def printedAt (p : Edit) (d : Doc) :=
  (execute paint mark restore p d (s := []) ()).1.1

def shownAt (p : Edit) (r : Stored) :=
  (execute change cons (reset 0) p r (s := []) ()).1.1.reverse

theorem same_render (p : Edit) (r : Stored) : shownAt p r = printedAt p (decode r) := by
  have h := ((across 0) (lower (Γ := [.base]) p .here)
    (x := ((),r)) (y := ((),decode r)) ⟨trivial,rfl⟩ (s := []) (u := []) () ()).1
  have l := StackMachine.interpreted_agrees Interpretation.ident (meaning change cons (reset 0))
    (lower (Γ := [.base]) p .here) [] ((),r) ()
  have t := StackMachine.interpreted_agrees Interpretation.ident (meaning paint mark restore)
    (lower (Γ := [.base]) p .here) [] ((),decode r) ()
  rw [Interpretation.translate_ident] at l t
  have left := congrArg (fun z : Stored × Unit => (decode z.1).1) l
  have right := congrArg (fun z : Doc × Unit => z.1.1) t
  exact (left.symm.trans (congrArg Prod.fst h)).trans right

theorem context (x : Stored) (y : Doc) :
    (∀ p, shownAt p x = printedAt p y) ↔ decode x = y := by
  simp only [same_render,printedAt,complete]
  exact suffixes (decode x) y

theorem agrees (p : Edit) (r : Stored) :
    shownAt (erase p) r = printedAt (erase p) (decode r) :=
  same_render _ _

end Style
