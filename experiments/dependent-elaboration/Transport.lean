import SquareKit.FiniteOverlap.CompositionComponents

/-! Compare a typed component lemma with the production equality eliminations. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section
namespace SquareKit.FiniteOverlap

namespace GlobalTransportEvaluation
open CategoryTheory Bicategory SquareKit GlobalPair FiniteHigherCell
open scoped Pseudofunctor.StrongTrans
variable {A B : Type} [Bicategory.{0,0} A] [Bicategory.{0,0} B]

private theorem evaluated {P Q : Pseudofunctor A B} {a b : P ⟶ Q}
    {m : a ≅ b} {x : A} {n : a.app x ≅ b.app x}
    (h : m.hom.as.app x = n.hom) : HEq (appIso m x) n :=
  heq_of_eq (Iso.ext h)

theorem leftProbe {F G H : Pseudofunctor A B} (e : F = G)
    (p : F.toPrelaxFunctor = G.toPrelaxFunctor) (a : G ⟶ H) (x : A) :
    HEq (appIso (transportLeft e p a) x) (λ_ (a.app x)) := by
  cases e
  apply evaluated
  simp [transportLeft, ConstantIndexedCone.rebase]

theorem fiveProbe {F G H F' G' H' : Pseudofunctor A B}
    (a : F ⟶ G) (b : G' ⟶ H) (eF : F = F') (eG : G = G') (eH : H = H')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    (pH : H.toPrelaxFunctor = H'.toPrelaxFunctor) (x : A) :
    HEq (appIso (fiveTransport a b eF eG eH pF pG pH) x)
      ((λ_ (a.app x ≫ 𝟙 (G.obj x) ≫ (rebase b eG.symm rfl pG.symm rfl).app x ≫ 𝟙 (H.obj x))) ≪≫
        whiskerLeftIso (a.app x) ((λ_ ((rebase b eG.symm rfl pG.symm rfl).app x ≫ 𝟙 (H.obj x))) ≪≫ (ρ_ ((rebase b eG.symm rfl pG.symm rfl).app x)))) := by
  cases eF
  cases eG
  cases eH
  apply evaluated
  dsimp +instances [fiveTransport, transportSandwich, transportLeft, transportRight,
    rebase, ConstantIndexedCone.rebase, Pseudofunctor.StrongTrans.isoMk]
  bicategory

theorem rightProbe {F G H : Pseudofunctor A B} (a : F ⟶ G) (e : G = H)
    (p : G.toPrelaxFunctor = H.toPrelaxFunctor) (x : A) :
    HEq (appIso (transportRight a e p) x) (ρ_ (a.app x)) := by
  cases e
  apply evaluated
  simp [transportRight, ConstantIndexedCone.rebase]

theorem rebasedProbe {F G F' G' : Pseudofunctor A B}
    (eF : F = F') (eG : G = G')
    (pF : F.toPrelaxFunctor = F'.toPrelaxFunctor)
    (pG : G.toPrelaxFunctor = G'.toPrelaxFunctor)
    {a b : F ⟶ G} (m : a ≅ b) (x : A) :
    HEq (appIso (rebaseIso eF eG pF pG m) x) (appIso m x) := by
  cases eF
  cases eG
  apply evaluated
  rfl

end GlobalTransportEvaluation
end SquareKit.FiniteOverlap
