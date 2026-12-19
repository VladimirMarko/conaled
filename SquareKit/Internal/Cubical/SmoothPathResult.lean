import SquareKit.Internal.Cubical.SmoothRuleInstance

/-! A path-valued application of a fixed induction rule. The datum reads
back as the specified line and computation takes place in the path display. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.AtType
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed
universe u
variable {A X L : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    (E : AtType a b x) {T D : Ordinary.{u+1}} {q : T ⟶ D} {P : δ X ⟶ D}
    {m : Bool → (δ X ⟶ T)} (e : Along q P m)
    (Q : LocalOperations q) (s : SmallFibers.{u+1,u} q)
    (H : Line (δ A) T) (v : H.Above q (Line.const (delta x ≫ P)))
    (w : ∀ j, H.atEnd j = delta x ≫ m j)

include s in
theorem path_small : SmallFibers.{u+1,u} e.display :=
  Vertical.small_fibers (SmallFibers.pull s (IsPullback.of_hasPullback q P))

structure PathResult (E : AtType a b x) (e : Along q P m) (Q : LocalOperations q)
    (s : SmallFibers.{u+1,u} q) (H : Line (δ A) T) where
  datum : δ A ⟶ e.total
  over : datum ≫ e.display = delta x
  read : e.line datum = H
  term : E.Result (Q.paths e) (path_small e s) (𝟙 _) datum

include v w in
theorem path_result : Nonempty (PathResult E e Q s H) := by
  obtain ⟨z, h, t⟩ := e.line_exists (delta x) H v w
  obtain ⟨S⟩ := E.run (Q.paths e) (path_small e s) (P := 𝟙 _) (h.trans (Category.comp_id _).symm)
  exact ⟨⟨z, h, t, S⟩⟩

namespace PathResult
variable {E e Q s H} (R : PathResult E e Q s H)
abbrev line := e.line R.term.value

theorem above : R.line.Above q (Line.const P) := by
  have u : R.line.Above q (Line.const (R.term.value ≫ e.display ≫ P)) := e.line_above _
  rw [← Category.assoc, R.term.over, Category.id_comp] at u
  exact @u

theorem endpoint (j : Bool) : R.line.atEnd j = m j := by
  rw [line, e.line_end, R.term.over, Category.id_comp]

theorem compute :
    e.line (R.term.beta.atEnd false) = R.line.reindex (delta x) ∧
    e.line (R.term.beta.atEnd true) = H := by
  rw [R.term.start, R.term.finish, R.read, e.line_pre]
  exact ⟨rfl, rfl⟩
end PathResult
end SquareKit.Cubical.SmoothModes.Crisp.AtType
