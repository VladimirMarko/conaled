import SquareKit.Internal.Cubical.SmoothEquivParameter
import SquareKit.Internal.Cubical.SmoothFlatEquivalence

/-! Locality and internal evidence for exchange at crisp endpoints. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory IndexedTree Points Vertical
universe u v
variable {K : Presheaf.Context.{u}} {A : Ordinary.{u}} {p : A ⟶ δ K} {a : Bool → (δ K ⟶ A)}
    (ha : ∀ i, a i ≫ p = 𝟙 _) {F : Composition p} (hF : F.Lawful)

theorem raw_small (hp : SmallFibers.{u, v} p) : SmallFibers.{u, v} (raw.map p) :=
  fun {_ I} w => hp (X := here) (I := I) w

theorem small (hp : SmallFibers.{u, v} p) : SmallFibers.{u, v} (display p) :=
  SmallFibers.trees (raw_small hp)

theorem exchange_bound (hp : SmallFibers.{u, v} p) (a : Bool → (δ K ⟶ A)) :
    SmallFibers.{u, v} (EquivalenceSpace.display (source p a) (target p a)) :=
  EquivalenceSpace.small (small (small_fibers hp)) (small_fibers (small hp))

def sourceOps : LocalOperations (source p a) where
  comp := _
  lawful := filled (compose_lawful ha hF)
  patch := patch (proj p a)

def targetOps : LocalOperations (target p a) where
  comp := _
  lawful := compose_lawful (fun i => intro_over p (ha i)) (filled hF)
  patch := patching (patch p) (fun i => intro_over p (ha i)) (Composition.homogeneous_lawful (filled hF))

def exchangeOps := EquivalenceSpace.localOps (sourceOps ha hF) (targetOps ha hF)

include ha hF in
theorem Exchange.term (x : Exchange p a) :
    ∃ z : δ K ⟶ EquivalenceSpace.total (source p a) (target p a),
      EquivalenceSpace.Represents (source p a) (target p a) (𝟙 _) z (source p a) (target p a)
        x.forward (𝟙 _) (𝟙 _) :=
  EquivalenceSpace.represents x.inverse (targetOps ha hF).lawful (sourceOps ha hF).lawful
end SquareKit.Cubical.SmoothModes.Flat
