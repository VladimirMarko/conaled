import SquareKit.Internal.Cubical.SmoothInternalClosure
import SquareKit.Internal.Cubical.SmoothFlatEquivalence

/-! Recover the inverse and its witness from the internal evidence for Flat exchange. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothInternalEquivalence
open CategoryTheory SquareKit.Cubical SmoothModes IndexedTree Points Flat
universe u
variable {K : Presheaf.Context.{u}} {A : Ordinary.{u}} {p : A ⟶ δ K} {a : Bool → (δ K ⟶ A)}
    (ha : ∀ i, a i ≫ p = 𝟙 _) {F : Composition p} (hF : F.Lawful) (x : Exchange p a)

include ha hF in
theorem recovery :
    let q := DisplayedFiber.target x.inverse.over
    ∃ (z : δ K ⟶ DisplayedFiber.proofs (target p a) q)
      (w : z ≫ DisplayedFiber.isEquiv (target p a) q = 𝟙 _),
      let c := DisplayedFiber.centerAt (IsPullback.of_id_fst (f := target p a)) q z w
      c ≫ DisplayedFiber.source x.inverse.over = x.inverse.inv ∧ c ≫ q = 𝟙 _ ∧
        (DisplayedFiber.family x.inverse.over).line c = x.inverse.right :=
  x.inverse.internal (Vertical.compose_lawful (fun i => intro_over p (ha i)) (filled hF))
    (filled (Vertical.compose_lawful ha hF))
end Examples.SmoothInternalEquivalence
