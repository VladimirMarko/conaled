import SquareKit.Internal.Cubical.SmoothEncodeBoxPath

/-! Apply ordinary path induction to the other composite. The induction
witness retains the computation at the given constant path. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Recenter
open CategoryTheory Limits IndexedTree Vertical
universe u
variable {Y W T : Ordinary.{u}} {q : Y ⟶ W} {y : W ⟶ Y} (hy : y ≫ q = 𝟙 _)
    {p : T ⟶ Y} {f : T ⟶ (singleton hy).total}
    (v : VerticalInverse p (singleton hy).display f)
    {b : W ⟶ (singleton hy).total} (h : b ≫ (singleton hy).display = y)
    {F : Composition q} (hf : F.Lawful)

abbrev recoverEnds : Bool → ((singleton hy).total ⟶ (singleton hy).total) :=
  Bool.rec (v.inv ≫ f) (𝟙 _)

theorem recover_along : Along (singleton hy).display (singleton hy).display (recoverEnds hy v) := by
  constructor
  intro i
  cases i
  · exact (Category.assoc _ _ _).trans ((congrArg (v.inv ≫ ·) v.over).trans v.inv_over)
  · exact Category.id_comp _

include h hf in
theorem decode_encode (J : Line W (singleton hy).total)
    (o : J.Above (singleton hy).display (Line.const (b ≫ (singleton hy).display)))
    (l : J.atEnd false = b ≫ v.inv ≫ f) (r : J.atEnd true = b) :
    let e := recover_along hy v
    let G := Vertical.compose e.section_right
      (Composition.pull_lawful ((singleton hy).lawful hf) (IsPullback.of_hasPullback _ _))
    ∃ (z : W ⟶ e.total) (I : Induction G b ((singleton hy).display ≫ q) z)
      (V : VerticalInverse p (singleton hy).display f),
      e.line z = J ∧ V.inv = v.inv ∧ V.left = v.left ∧ V.right = e.line (I.lift.atEnd true) := by
  intro e G
  obtain ⟨z, hz, a⟩ := e.line_exists b J o (by
    intro i
    cases i
    · exact l
    · exact r.trans (Category.comp_id _).symm)
  obtain ⟨c, j⟩ := singleton_contraction hf hy
  have g : G.Lawful := e.lawful ((singleton hy).lawful hf)
  obtain ⟨I⟩ := induce (Composition.total_lawful ((singleton hy).lawful hf) hf)
    g (by rw [← Category.assoc, h, hy]) hz c j
  have t : (e.line (I.lift.atEnd true)).Above (singleton hy).display
      (Line.const ((I.lift.atEnd true) ≫ e.display ≫ (singleton hy).display)) := e.line_above _
  rw [← Category.assoc, I.section_over g, Category.id_comp] at t
  have w (i) : (e.line (I.lift.atEnd true)).atEnd i = recoverEnds hy v i := by
    rw [e.line_end, I.section_over g, Category.id_comp]
  let V : VerticalInverse p (singleton hy).display f :=
    { v with right := e.line (I.lift.atEnd true), right_over := t, right_start := w false, right_finish := w true }
  exact ⟨z, I, V, a, rfl, rfl, rfl⟩

end SquareKit.Cubical.SmoothModes.Recenter

namespace SquareKit.Cubical.SmoothModes.Flat.Decoded
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Recenter
universe u
variable {K : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {hx : x ≫ p = 𝟙 _}
    {a : Bool → (δ (A.obj here) ⟶ B)}
    {c : Extension (box p) (source q a)} (D : Decoded hx c)
    (P : LocalOperations p) (H : Line (δ K) (singleton (intro_over p hx)).total)
    (h : H.Above (singleton (intro_over p hx)).display
      (Line.const (raw.map D.reflPath ≫ inner c ≫ c.display)))
    (l : H.atEnd false = raw.map D.reflPath ≫ inner c ≫ D.decode)

include P h l in
theorem right_composite :
    Nonempty (PathComposite (singleton (intro_over p hx)).display
      (D.reflBox ≫ (singleton (intro_over p hx)).display) (D.encodeRefl.post D.decode) H) := by
  have e : D.reflBox ≫ (singleton (intro_over p hx)).display =
      raw.map D.reflPath ≫ inner c ≫ c.display :=
    D.base.trans ((boxed_point c.unit_square D.over).symm.trans (Category.assoc _ _ _))
  have k : (D.encodeRefl.post D.decode).Above (singleton (intro_over p hx)).display
      (Line.const (raw.map D.reflPath ≫ inner c ≫ c.display)) :=
    fun t j => (congrArg (fun g => atLabel g (D.encodeRefl.val t j)) D.laws.over).trans
      (D.encodeRefl_above t j)
  rw [e]
  exact compose_lines ((singleton (intro_over p hx)).lawful (Flat.filled P.lawful))
    k h ((congrArg (· ≫ D.decode) D.encodeRefl_finish).trans
      ((Category.assoc _ _ _).trans l.symm))

end SquareKit.Cubical.SmoothModes.Flat.Decoded
