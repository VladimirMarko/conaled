import Examples.SmoothConstructorCode
import Examples.SmoothIndexedTree

/-! Recovery for a dependent composite of two local displays. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace MixedTrial
open CategoryTheory Limits SquareKit.Cubical.SmoothModes IndexedTree
universe u
variable {W A B V C D U E F S T : Ordinary.{u}}
  {a : A ⟶ W} {b : B ⟶ A} {c : C ⟶ V} {d : D ⟶ C} {e : E ⟶ U} {f : F ⟶ E}
  {q : T ⟶ S} {σ : V ⟶ W} {i : C ⟶ A} {j : D ⟶ B}
  {τ : U ⟶ V} {k : E ⟶ C} {l : F ⟶ D}
  {P : LocalOperations a} {R : LocalOperations b} {Q : LocalOperations q}
  (code : LocalCode (P.sum R) Q) (h : IsPullback i c a σ) (g : IsPullback j d b i)
  (h' : IsPullback k e c τ) (g' : IsPullback l f d k)

private theorem operations_eq {Y Z : LocalOperations (b ≫ a)}
    (hc : Y.comp = Z.comp) (hp : Y.patch = Z.patch) : Y = Z := by
  cases Y
  cases Z
  congr

include code h g in
theorem changed :
    let s := g.paste_vert h
    let t := s.paste_horiz code.square
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s ∧
    Q.patch.pull t = (P.sum R).patch.pull s := by
  intro s t
  constructor
  · refine (Composition.pull_paste Q.lawful code.square s).symm.trans ?_
    exact congrArg (fun Y : LocalOperations (b ≫ a) => (Y.pull s).comp)
      (operations_eq (Y := Q.pull code.square) (Z := P.sum R) code.recover code.patches)
  · exact (Q.patch.pull_paste code.square s).symm.trans
      (congrArg (fun Z => Patching.pull Z s) code.patches)

include code h g in
theorem using_pre :
    let s := g.paste_vert h
    let t := s.paste_horiz code.square
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s ∧
    Q.patch.pull t = (P.sum R).patch.pull s :=
  ⟨(code.pre (g.paste_vert h)).recover, (code.pre (g.paste_vert h)).patches⟩

include code h g h' g' in
theorem twice :
    let s := g.paste_vert h
    let r := g'.paste_vert h'
    let z := (code.pre s).pre r
    z.code = τ ≫ σ ≫ code.code ∧ z.map = l ≫ j ≫ code.map ∧
    Composition.pull Q.lawful z.square = ((P.sum R).pull (r.paste_horiz s)).comp ∧
    Q.patch.pull z.square = ((P.sum R).pull (r.paste_horiz s)).patch := by
  intro s r z
  exact ⟨rfl, rfl, z.recover.trans (Composition.pull_paste (P.sum R).lawful s r),
    z.patches.trans ((P.sum R).patch.pull_paste s r)⟩

theorem unit (e₀ : IsPullback (𝟙 B) (b ≫ a) (b ≫ a) (𝟙 W)) :
    Composition.pull (P.sum R).lawful e₀ = (P.sum R).comp ∧
    (P.sum R).patch.pull e₀ = (P.sum R).patch :=
  ⟨Composition.pull_id _ e₀, (P.sum R).patch.pull_id e₀⟩
end MixedTrial

namespace MixedTrial
open SquareKit.Cubical.SmoothModes.ConstructorSpace
open SquareKit.Cubical.SmoothModes.Mixed.Decoding

-- Supplying the generic sum leaves only the two input squares per substitution.
#check changed sigmaLocal
#check twice sigmaLocal
#print axioms changed
#print axioms twice
end MixedTrial

-- The same projection can carry two observably different choices.
#check Examples.SmoothIndexedTree.distinct_at_empty
#print axioms Examples.SmoothIndexedTree.distinct_at_empty
