import SquareKit.Internal.Cubical.SmoothRaiseComposition

/-! A compatible family of maps on raised small probes determines a map
on an arbitrary parameter in the larger ambient universe. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Opposite SmoothPresentationSite IndexedTree StageBox SmoothModes.Composition
universe u v
variable {A B : Ordinary.{max u v}} {P Q : Ordinary.{u}}

structure OnProbes (A B : Ordinary.{max u v}) where
  app : ∀ {T : Ordinary.{u}}, (raise.{u, v}.obj T ⟶ A) → (raise.obj T ⟶ B)
  pre : ∀ {T S : Ordinary.{u}} (s : raise.{u, v}.obj T ⟶ A) (t : S ⟶ T),
    app (raise.map t ≫ s) = raise.map t ≫ app s

namespace OnProbes
variable (d : OnProbes.{u, v} A B)
def assemble : A ⟶ B :=
  transformation (fun {X I} x => atLabel (d.app (probeMap x)) (X := X) (I := I) ⟨origin X I⟩)
    (by
      intro X Y I J x f k
      rw [probeMap_move, d.pre]
      refine (label_move (d.app (probeMap x)) (X := X) (I := I) ⟨origin X I⟩ f k).symm.trans ?_
      let a : Value (probe.{u} X I) Y J := (f, ⟨k.unop⟩)
      symm
      exact congrArg (atLabel (d.app (probeMap x)) (X := Y) (I := J))
        (congrArg ULift.up ((observe_origin a).trans (move_origin f k).symm)))

theorem read (s : raise.{u, v}.obj P ⟶ A) : s ≫ d.assemble = d.app s := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro x
  change atLabel (d.app (probeMap (atLabel s x))) (X := X) (I := I) ⟨origin X I⟩ = _
  rw [probeMap_post]
  have t : probeMap.{u, v} x = raise.map (observe (M := P) x.down) := rfl
  rw [t, d.pre]
  exact congrArg (atLabel (d.app s) (X := X) (I := I)) (congrArg ULift.up (observe_origin x.down))
end OnProbes
end SquareKit.Cubical.SmoothModes
