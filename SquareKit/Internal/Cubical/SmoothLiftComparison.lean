import SquareKit.Internal.Cubical.SmoothVerticalAlong

/-! Two lifts ending at the same point have vertically connected starts. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u
variable {W M D P : Ordinary.{u}} {p : M ⟶ W} {w : D ⟶ W} {a : Bool → (D ⟶ M)}

theorem Vertical.Along.compare_start (e : Along p w a)
    {F : Composition p} (hF : F.Lawful) (L : Line P D)
    (h : L.atEnd true ≫ a false = L.atEnd true ≫ a true) :
    ∃ K : Line P M, K.Above p (Line.const (L.atEnd false ≫ w)) ∧
      K.atEnd false = L.atEnd false ≫ a false ∧ K.atEnd true = L.atEnd false ≫ a true := by
  have z : (Line.const (L.atEnd true ≫ a false)).Above p (Line.const (L.atEnd true ≫ w)) := by
    intro X I x r
    exact congrArg (fun f => atLabel f x) (show (L.atEnd true ≫ a false) ≫ p = _ by
      rw [Category.assoc, e.over])
  obtain ⟨b, hb, _⟩ := e.line_exists (L.atEnd true) _ z
    (by intro i; cases i; rfl; exact h)
  let G := Vertical.compose e.section_right
    (Composition.pull_lawful hF (IsPullback.of_hasPullback p w))
  let t := (G.returnLine L b hb).atEnd false
  have ht : t ≫ e.display = L.atEnd false :=
    Line.Above.atEnd (G.returnLine_over (e.lawful hF) hb) false
  refine ⟨e.line t, ?_, (e.line_end t false).trans (congrArg (· ≫ a false) ht),
    (e.line_end t true).trans (congrArg (· ≫ a true) ht)⟩
  have k : (e.line t).Above p (Line.const (t ≫ e.display ≫ w)) := e.line_above t
  rw [← Category.assoc, ht] at k
  exact @k

open PathStart
theorem compare_lifts {F : Composition p} (hF : F.Lawful)
    {K J : Line P M} {L : Line P W} (hK : K.Above p L) (hJ : J.Above p L)
    (h : K.atEnd true = J.atEnd true) :
    ∃ H : Line P M, H.Above p (Line.const (L.atEnd false)) ∧
      H.atEnd false = K.atEnd false ∧ H.atEnd true = J.atEnd false := by
  let a : Bool → (cylinder P ⟶ M) := Bool.rec K.traceMap J.traceMap
  have q (B : Line P M) (k : B.Above p L) : B.traceMap ≫ p = L.traceMap :=
    (Line.traceMap_post B p).symm.trans (congrArg Line.traceMap (Line.ext k))
  have e : Vertical.Along p L.traceMap a := ⟨by intro i; cases i; exact q K hK; exact q J hJ⟩
  exact e.compare_start hF (Line.fromTrace (𝟙 (cylinder P))) h
end SquareKit.Cubical.SmoothModes
