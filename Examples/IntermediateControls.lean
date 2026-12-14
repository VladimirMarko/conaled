import Examples.IntermediateReplay

/-! Same successful endpoints, different observations at the middle model. -/
namespace SquareKit.FiniteTheory.Comparison.Toggle

def ops : Vocabulary := [⟨"step",.unary⟩]
abbrev l : Site := ⟨"left",1,[2,2],[("step",[0,1])]⟩
abbrev m : Site := ⟨"middle",1,[2,2],[("step",[1,0])]⟩
abbrev r : Site := {l with name := "right"}

def term : Program ops := .prim (.call ⟨"step",.unary⟩ (by decide)) (.var .here)
def any : Grid := [1,1,1,1]
def same : Grid := [1,0,0,1]
abbrev sample (g : Grid) : Query := ⟨ops,l,r,.through m g g,term,0,0,0,0⟩
def early : Visit := ⟨"middle",0,0,1⟩
def late : Visit := ⟨"middle",1,1,0⟩

theorem many : (sample any).Confirms ⟨.ascending,early,0,0⟩ ∧
    (sample any).Confirms ⟨.descending,late,0,0⟩ ∧
    (sample any).Confirms ⟨.supplied,late,0,0⟩ ∧
    ¬ (sample any).Accepts early .unique ∧ ¬ (sample any).Accepts late .ascending ∧
    Transports l m any ∧ Transports m r any := by decide +kernel

theorem failure : (sample same).Accepts early .unique ∧
    ¬ Link.Laws ops (edge l m same) l.model m.model ∧
    ¬ Link.Laws ops (edge m r same) m.model r.model ∧
    ¬ (sample same).Checks (.success 0 0) ∧
    ¬ (sample same).path.Followed 0 0 0 0 term early := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨z,u,_,e,h⟩
  have hu : u = 0 := Fin.ext (congrArg Visit.input e)
  subst u
  exact (by decide : ¬ edge l m same 0 1) h.2.2.1

theorem endpoints : (sample same).Meaning (.success 0 0) := by
  refine ⟨Link.Laws.preserves (by decide +kernel),?_,by decide +kernel,
    by decide +kernel,rfl,rfl⟩
  intro x v y w h
  have id : ∀ x v : Value 1, run l.model term x v = v := by decide +kernel
  change Path.Admits (L := l) (R := r) x (run l.model term x v) y (run l.model term y w)
    (.through m same same)
  rw [id x v, id y w]
  exact h

/-- Forget the search policy without checking the endpoints again. -/
example : (sample any).Checks (.success 0 0) ∧ early.output ≠ late.output :=
  ⟨((sample any).confirms_iff _ |>.mp many.2.1).1, by decide⟩

/-- Even the unique input witness cannot repair the failed primitive laws. -/
example (o : Visit) (h : (sample same).Reports o) : o = early :=
  (((sample same).unique_iff early).mp failure.1).2 o h

end SquareKit.FiniteTheory.Comparison.Toggle
