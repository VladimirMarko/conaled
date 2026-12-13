import Examples.SmoothConstructorCode

/-! Recovery for a dependent composite of two local displays. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace MixedTrial
open CategoryTheory Limits SquareKit.Cubical.SmoothModes IndexedTree
universe u
variable {W A B V C D S T : Ordinary.{u}}
  {a : A ⟶ W} {b : B ⟶ A} {c : C ⟶ V} {d : D ⟶ C}
  {q : T ⟶ S} {σ : V ⟶ W} {i : C ⟶ A} {j : D ⟶ B}
  {P : LocalOperations a} {R : LocalOperations b} {Q : LocalOperations q}
  (code : LocalCode (P.sum R) Q) (h : IsPullback i c a σ) (g : IsPullback j d b i)

include code h g in
theorem using_pre :
    let s := g.paste_vert h
    let t := s.paste_horiz code.square
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s ∧
    Q.patch.pull t = (P.sum R).patch.pull s :=
  ⟨(code.pre (g.paste_vert h)).recover, (code.pre (g.paste_vert h)).patches⟩

include code h g in
theorem native_search :
    let s := g.paste_vert h
    let t := s.paste_horiz code.square
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s ∧
    Q.patch.pull t = (P.sum R).patch.pull s := by
  intro s t
  show_term solve_by_elim only [And.intro, (code.pre s).patches, (code.pre s).recover]

section
variable {X Y : Ordinary.{u}} {p : X ⟶ Y} {J : LocalOperations p}
    {m : D ⟶ X} {r : D ⟶ V} {n : V ⟶ Y} (z : LocalCode J Q) (u : IsPullback m r p n)

theorem pre_comp :
    Composition.pull Q.lawful (u.paste_horiz z.square) = Composition.pull J.lawful u :=
  (z.pre u).recover

theorem pre_patch : Q.patch.pull (u.paste_horiz z.square) = J.patch.pull u :=
  (z.pre u).patches
end

include code h g in
theorem infer_square :
    let s := g.paste_vert h
    let t := s.paste_horiz code.square
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s ∧
    Q.patch.pull t = (P.sum R).patch.pull s := by
  show_term solve_by_elim only [And.intro, pre_patch, pre_comp]

include code h g in
theorem replay :
    let s := g.paste_vert h
    let t := s.paste_horiz code.square
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s ∧
    Q.patch.pull t = (P.sum R).patch.pull s := by
  exact ⟨pre_comp code (IsPullback.paste_vert g h), pre_patch code (IsPullback.paste_vert g h)⟩

include code h g in
theorem swapped :
    let s := g.paste_vert h
    let t := s.paste_horiz code.square
    Q.patch.pull t = (P.sum R).patch.pull s ∧
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s := by
  show_term solve_by_elim only [And.intro, pre_patch, pre_comp]

include code h g in
theorem repair :
    let s := g.paste_vert h
    let t := s.paste_horiz code.square
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s ∧
    Q.patch.pull t = (P.sum R).patch.pull s := by
  fail_if_success solve_by_elim only [And.intro, pre_comp]
  apply_rules only [And.intro, pre_comp]
  trace_state
  exact (code.pre (g.paste_vert h)).patches

open SquareKit.Cubical.SmoothModes.ConstructorSpace
open SquareKit.Cubical.SmoothModes.Mixed.Decoding
#check infer_square sigmaLocal
#print axioms infer_square
#print axioms replay
end MixedTrial
