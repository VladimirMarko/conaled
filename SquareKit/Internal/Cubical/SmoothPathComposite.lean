import SquareKit.Internal.Cubical.SmoothVerticalAlong
import SquareKit.Internal.Cubical.SmoothVerticalPatch

/-! Compose vertical paths by filling a square. The left edge runs forward,
the right edge backwards and the common target along the top stays fixed.
Keep the square so clients can recover the composition boundary. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Box PathStart
universe u
variable {W M P : Ordinary.{u}} {p : M ⟶ W} {w : P ⟶ W}

structure PathComposite (p : M ⟶ W) (w : P ⟶ W) (L R : Line P M) where
  square : Line (cylinder P) M
  vertical : square.Above p (Line.const (parameter (Extent.top P) ≫ w))
  left : square.atEnd false = L.traceMap
  right : square.atEnd true = R.reverse.traceMap
  top : square.reindex (Vertical.insert P true) = Line.const (L.atEnd true)

variable {L R : Line P M}
def PathComposite.path (C : PathComposite p w L R) := C.square.reindex (Vertical.insert P false)

theorem compose_lines {F : Composition p} (hF : F.Lawful)
    (a : L.Above p (Line.const w)) (b : R.Above p (Line.const w))
    (l : L.atEnd true = R.atEnd false) : Nonempty (PathComposite p w L R) := by
  let v := parameter (Extent.top P) ≫ w
  let A : Bool → (cylinder P ⟶ M) := Bool.rec L.traceMap R.reverse.traceMap
  have y (J : Line P M) (h : J.Above p (Line.const w)) : J.traceMap ≫ p = v :=
    (Line.traceMap_post J p).symm.trans (congrArg Line.traceMap (show J.post p = Line.const w from Line.ext h))
  have e : Vertical.Along p v A := by
    constructor
    intro i
    cases i
    · exact y L a
    · exact y R.reverse (fun t j => b t (Chain.reverse j))
  let u := Vertical.insert P true
  have c : (Line.const (L.atEnd true)).Above p (Line.const (u ≫ v)) := by
    intro X I t j
    exact congrArg (fun g => atLabel g t) (Line.Above.atEnd a true)
  obtain ⟨z, h, t⟩ := e.line_exists u _ c (by
    intro i
    cases i
    · rfl
    · exact l.trans (Line.reverse_atEnd R true).symm)
  let G := Vertical.compose e.section_right
    (Composition.pull_lawful hF (IsPullback.of_hasPullback p v))
  let J := G.returnLine (Line.fromTrace (𝟙 (cylinder P))) z h
  have s : J.traceMap ≫ e.display = 𝟙 _ :=
    (Line.traceMap_post J _).symm.trans (congrArg Line.traceMap
      (show J.post e.display = Line.fromTrace (𝟙 (cylinder P)) from Line.ext (G.returnLine_over (e.lawful hF) h)))
  refine ⟨⟨e.line J.traceMap, ?_, ?_, ?_, ?_⟩⟩
  · have g : (e.line J.traceMap).Above p (Line.const (J.traceMap ≫ e.display ≫ v)) := e.line_above _
    rw [← Category.assoc, s, Category.id_comp] at g
    exact @g
  · rw [e.line_end, s, Category.id_comp]
  · rw [e.line_end, s, Category.id_comp]
  · rw [← e.line_pre]
    change e.line (J.atEnd true) = _
    exact (congrArg e.line (G.returnLine_start (e.lawful hF) h)).trans t

namespace PathComposite
variable (C : PathComposite p w L R)

theorem above : C.path.Above p (Line.const w) :=
  fun t i => C.vertical (atLabel (Vertical.insert P false) t) i

theorem start : C.path.atEnd false = L.atEnd false :=
  congrArg (Vertical.insert P false ≫ ·) C.left

theorem finish : C.path.atEnd true = R.atEnd true :=
  (congrArg (Vertical.insert P false ≫ ·) C.right).trans (Line.reverse_atEnd R false)
end PathComposite

end SquareKit.Cubical.SmoothModes
