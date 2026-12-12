import SquareKit.Internal.Cubical.SmoothExchangeTerm
import SquareKit.Internal.Cubical.SmoothCrispExchange

/-! Use one internal term at the generic pair and at every classified pair. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothExchangeTerm
open CategoryTheory SquareKit.Cubical SmoothModes IndexedTree Points Mixed Decoding Flat
universe u

theorem uniform {A V : Ordinary.{u}} {p : A ⟶ V} {F : Composition p} (hF : F.Lawful)
    (x : Pair.Rule p) :
    let t := source (Pair.display p) (Pair.ends p)
    let a := target (Pair.display p) (Pair.ends p)
    ∃ z : δ (Pair.context p) ⟶ EquivalenceSpace.total t a,
      EquivalenceSpace.Represents t a (𝟙 _) z t a x.forward (𝟙 _) (𝟙 _) ∧
      ∀ {L : Presheaf.Context.{u}} {B : Ordinary.{u}} {q : B ⟶ δ L}
        {m : B ⟶ A} {n : δ L ⟶ V} {b : Bool → (δ L ⟶ B)}
        (h : IsPullback m q p n) (hb : ∀ j, b j ≫ q = 𝟙 _),
        ∃ e : Exchange q b, x.inverse.Restricts e.inverse (Pair.left h hb) (Pair.right h hb) ∧
          let i := StageFilling.delta (Pair.classify p h hb)
          EquivalenceSpace.Represents t a i (i ≫ z) (source q b) (target q b)
            e.forward (Pair.left h hb) (Pair.right h hb) := by
  intro t a
  obtain ⟨z, w⟩ := x.term (Pair.over p) (Composition.pull_lawful hF (Pair.square p))
  refine ⟨z, w, ?_⟩
  intro L B q m n b h hb
  obtain ⟨e, r⟩ := Pair.apply_rule h hb x
  exact ⟨e, r, w.pre (source_square (Pair.lift_square p h hb) (Pair.lift_end p h hb) hb (Pair.over p))
    (target_square (Pair.lift_square p h hb) (Pair.lift_end p h hb) hb (Pair.over p)) e.inverse.over r.forward⟩

abbrev localWitness := uniform local_lawful.{u} Pair.localRule

/-- Even when the parameter map identifies distinct points, evaluation
between identity displays cannot permute them. -/
example {T A W V : Ordinary.{u}} {t : T ⟶ W} {a : A ⟶ W} {i : V ⟶ W}
    {z : V ⟶ EquivalenceSpace.total t a} {g : V ⟶ V} {j : V ⟶ T} {k : V ⟶ A}
    (h : EquivalenceSpace.Represents t a i z (𝟙 V) (𝟙 V) g j k) : g = 𝟙 V :=
  (Category.comp_id g).symm.trans h.1
end Examples.SmoothExchangeTerm
