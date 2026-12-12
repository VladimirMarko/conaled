import SquareKit.Internal.Cubical.SmoothPathLift
import SquareKit.Internal.Cubical.SmoothVerticalComposition
import SquareKit.Internal.Cubical.SmoothPullbackPatch
import SquareKit.Internal.Cubical.SmoothPullbackComposition

/-! Vertical paths over a parameter with endpoints in a displayed family. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Vertical
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {W M D P Q : Ordinary.{u}} {p : M ⟶ W} {w : D ⟶ W} {a : Bool → (D ⟶ M)}
    {x : P ⟶ D}

structure Along (p : M ⟶ W) (w : D ⟶ W) (a : Bool → (D ⟶ M)) : Prop where
  over : ∀ i, a i ≫ p = w

namespace Along
variable (e : Along p w a)

abbrev sectionAt (e : Along p w a) (i : Bool) :=
  pullback.lift (a i) (𝟙 D) ((e.over i).trans (Category.id_comp w).symm)

theorem section_right (i : Bool) : e.sectionAt i ≫ pullback.snd p w = 𝟙 D :=
  pullback.lift_snd _ _ _

abbrev display (e : Along p w a) := proj (pullback.snd p w) e.sectionAt
abbrev total (e : Along p w a) := paths (pullback.snd p w) e.sectionAt

theorem lawful {F : Composition p} (hF : F.Lawful) :
    (compose e.section_right (Composition.pull_lawful hF (IsPullback.of_hasPullback p w))).Lawful :=
  compose_lawful e.section_right _

abbrev line (e : Along p w a) (z : P ⟶ e.total) := (eval z).post (pullback.fst p w)

theorem line_above (z : P ⟶ e.total) :
    (e.line z).Above p (Line.const (z ≫ e.display ≫ w)) := by
  intro X I s r
  exact (Patching.square (pullback.condition (f := p) (g := w)) _).trans
    (congrArg (atLabel w) (eval_above z s r))

theorem line_end (z : P ⟶ e.total) (i : Bool) :
    (e.line z).atEnd i = (z ≫ e.display) ≫ a i := by
  refine (congrArg (· ≫ pullback.fst p w) (eval_end z i)).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg ((z ≫ e.display) ≫ ·) (pullback.lift_fst _ _ _))

theorem line_pre (z : P ⟶ e.total) (s : Q ⟶ P) : e.line (s ≫ z) = (e.line z).reindex s :=
  congrArg (fun K => Line.post K (pullback.fst p w)) (eval_reindex z s)

theorem line_ext {z z' : P ⟶ e.total} (h : z ≫ e.display = z' ≫ e.display)
    (l : e.line z = e.line z') : z = z' := by
  have k : eval z = eval z' := by
    apply Line.ext
    intro X I s r
    apply Types.ext_of_isPullback (((IsPullback.of_hasPullback p w).app X).app I)
    · exact congrArg (fun K : Line P M => K.val s r) l
    · exact (eval_above z s r).trans
        ((congrArg (fun m => atLabel m s) h).trans (eval_above z' s r).symm)
  have aux (x y : P ⟶ D) (K L : Line P (pullback p w)) (hK hL k l) (a : x = y) (b : K = L) :
      abstractPath (q := pullback.snd p w) (a := e.sectionAt) x K hK k = abstractPath y L hL l := by
    subst y L
    rfl
  exact (abstractPath_eval z).symm.trans
    ((aux _ _ _ _ _ _ _ _ h k).trans (abstractPath_eval z'))

theorem line_exists (x : P ⟶ D) (L : Line P M)
    (h : L.Above p (Line.const (x ≫ w))) (k : ∀ i, L.atEnd i = x ≫ a i) :
    ∃ z : P ⟶ e.total, z ≫ e.display = x ∧ e.line z = L := by
  let q := IsPullback.of_hasPullback p w
  obtain ⟨K, hx, hk⟩ := Line.pullback q L (Line.const x) (Line.ext h)
  have hv : K.Above (pullback.snd p w) (Line.const x) :=
    fun s r => congrArg (fun T : Line P D => T.val s r) hk
  have hy (i : Bool) : K.atEnd i = x ≫ e.sectionAt i := by
    apply pullback.hom_ext
    · rw [Category.assoc, show e.sectionAt i ≫ pullback.fst p w = a i from pullback.lift_fst _ _ _]
      exact (congrArg (fun m => Line.atEnd m i) hx).trans (k i)
    · rw [Category.assoc, e.section_right, Category.comp_id]
      exact Line.Above.atEnd hv i
  exact ⟨abstractPath x K hv hy, rfl, (congrArg (fun N => Line.post N (pullback.fst p w))
    (eval_abstractPath x K hv hy)).trans hx⟩

end Along
end SquareKit.Cubical.SmoothModes.Vertical
