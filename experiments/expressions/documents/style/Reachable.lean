import AcrossStyle

namespace Style
open FirstOrderCompiler

def produce (b : Bool) : Word → Edit
  | [] => .chooseStyle b
  | x :: xs => .seq (.chooseStyle x) (.seq .stamp (produce b xs))

theorem produced (b : Bool) (w : Word) (d : Doc) :
    run (produce b w) d = (d.1 ++ w,b) := by
  induction w generalizing d with
  | nil => simp [produce,run,act,paint]
  | cons x xs ih =>
    change run (produce b xs) (d.1 ++ [x],x) = _
    rw [ih]
    simp

/-- The local operation is forced on precisely the append extensions. -/
theorem forced (op : Doc → Doc → Doc) :
    (∀ p, act paint mark op p = run p) ↔
      ∀ (d : Doc) (w : Word) (b : Bool), op d (d.1 ++ w,b) = (d.1 ++ w,d.2) := by
  constructor
  · intro h d w b
    have eq := congrFun (h (.locally (produce b w))) d
    change op d (act paint mark op (produce b w) d) = restore d (run (produce b w) d) at eq
    rw [h,produced] at eq
    exact eq
  · intro h p
    induction p with
    | skip | chooseStyle _ | stamp => rfl
    | seq p q ih jh =>
      simp only [act,ih,jh]
      rfl
    | locally p ih =>
      funext d
      change op d (act paint mark op p d) = restore d (run p d)
      have eq : run p d = (d.1 ++ printed p d.2,(run p d).2) := Prod.ext (factor p d) rfl
      rw [ih,eq]
      exact h _ _ _

/-- Behaves differently only when the body shortens the document. -/
def unusual (d r : Doc) : Doc :=
  if r.1.length < d.1.length then (r.1,!d.2) else restore d r

theorem on_edits (p : Edit) : act paint mark unusual p = run p := by
  apply (forced unusual).mpr
  intro d w b
  simp [unusual,restore]

theorem every_edit (p : Edit) (r : Stored) :
    decode (store 0 p r) = act paint mark unusual p (decode r) := by
  rw [on_edits,simulation]

theorem independent : ¬StackMachine.Across relation (Interpretation.ident (P := Op))
    Interpretation.ident (meaning change cons (reset 0)) (meaning paint mark unusual) := by
  intro h
  have mismatch : decode (reset 0 ([true],false,0) ([],false,0)) =
      unusual ([true],false) ([],false) :=
    (StackMachine.across_iff relation (Interpretation.ident (P := Op)) Interpretation.ident
      (meaning change cons (reset 0)) (meaning paint mark unusual)).mp h Op.restore
      (x := (([true],false,0),([],false,0))) (y := (([true],false),([],false)))
      ⟨rfl,rfl⟩
  exact Bool.false_ne_true (congrArg Prod.snd mismatch)

end Style
