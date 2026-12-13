import Examples.SmoothConstructorCode
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Pending
open CategoryTheory Limits SquareKit.Cubical.SmoothModes IndexedTree
universe u
variable {W A B V C D S T : Ordinary.{u}}
  {a : A ⟶ W} {b : B ⟶ A} {c : C ⟶ V} {d : D ⟶ C}
  {q : T ⟶ S} {σ : V ⟶ W} {i : C ⟶ A} {j : D ⟶ B}
  {P : LocalOperations a} {R : LocalOperations b} {Q : LocalOperations q}
  (d₀ : DisplayCode (P.sum R).comp Q.lawful) (h : IsPullback i c a σ) (g : IsPullback j d b i)

include d₀ h g in
theorem composition :
    let s := g.paste_vert h
    Composition.pull Q.lawful (s.paste_horiz d₀.square) =
      Composition.pull (P.sum R).lawful s :=
  (d₀.pre (g.paste_vert h)).recover

include d₀ h g in
theorem upgrade (hp : Q.patch.pull d₀.square = (P.sum R).patch) :
    let s := g.paste_vert h
    let t := s.paste_horiz d₀.square
    Composition.pull Q.lawful t = Composition.pull (P.sum R).lawful s ∧
    Q.patch.pull t = (P.sum R).patch.pull s :=
  ⟨composition d₀ h g, ((show LocalCode (P.sum R) Q from ⟨d₀, hp⟩).pre (g.paste_vert h)).patches⟩

end Pending

namespace Pending
open CategoryTheory Limits SquareKit.Cubical.SmoothModes IndexedTree Mixed.Decoding
universe u
variable {A W V B : Ordinary.{u+1}} {π : A ⟶ W} {r : B ⟶ V}
  {m : B ⟶ A} {n : V ⟶ W} {op : Composition π}

/-- No local patch is present even on the original display. -/
def filled (small : SmallFibers.{u+1,u} π) (law : op.Lawful) (s : IsPullback m r π n) :
    DisplayCode (Composition.pull law s) composition_lawful.{u} :=
  (classifyFilled small law).pre s

end Pending
