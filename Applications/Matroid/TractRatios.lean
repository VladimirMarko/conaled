import Applications.Matroid.CrossRatioObservation
import Applications.Matroid.WeakRescaling

/-! # Cross-ratio separation for weak and strong tract representations -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients ExchangeNormalization
variable {E F G : Type*} [Finite E] {M : _root_.Matroid E} {r : ℕ}
  [CommGroupWithZero F] [NullRelation F] [Tract F]
  [CommGroupWithZero G] [NullRelation G] [Tract G]
  (L : BasisListing M r)

attribute [local instance] LongNull.bandOfTract LongNull.tractOfTract

namespace WeakRescalingClasses

/-- Along a closed path, the change of target leaves the units unchanged. -/
def holonomy {x : E} (a : WeakRescalingClasses M r F) (p : Path M x x) : Fˣ :=
  RescalingClasses.holonomy (F := LongNull F) L a p

def crossRatio (a : WeakRescalingClasses M r F) (Q : BasisQuadrangle M) : Fˣ :=
  holonomy L a Q.loop

theorem holonomy_push {x : E} (a : WeakRescalingClasses M r F) (p : Path M x x)
    (f : F →*₀ G) (hf : ShortNull.Preserves f) :
    holonomy L (push f hf a) p = Units.map f.toMonoidHom (holonomy L a p) :=
  RescalingClasses.holonomy_map L a p (LongNull.push f hf)

theorem holonomy_map {x : E} (a : WeakRescalingClasses M r F) (p : Path M x x)
    (f : Hom F G) : holonomy L (map f a) p = f.onUnits (holonomy L a p) :=
  holonomy_push L a p f.toMonoidWithZeroHom (fun _ h _ ↦ f.map_null h)

theorem crossRatio_map (a : WeakRescalingClasses M r F) (Q : BasisQuadrangle M)
    (f : Hom F G) : crossRatio L (map f a) Q = f.onUnits (crossRatio L a Q) :=
  holonomy_map L a Q.loop f

theorem eq_iff_ratios (a b : WeakRescalingClasses M r F) :
    a = b ↔ ∀ Q : BasisQuadrangle M, Q.Nondegenerate → crossRatio L a Q = crossRatio L b Q :=
  RescalingClasses.eq_iff_ratios L a b

include L in
/-- Extending coefficients injectively cannot identify distinct orbits. -/
theorem map_injective (f : Hom F G) (hf : Function.Injective f) :
    Function.Injective (map (M := M) (r := r) f) := by
  intro a b h
  refine (eq_iff_ratios L a b).mpr fun Q hQ ↦ Units.ext (hf ?_)
  have e := (eq_iff_ratios L _ _).mp h Q hQ
  rw [crossRatio_map,crossRatio_map] at e
  exact congrArg Units.val e

theorem rescaling_iff_ratios (P Q : WeakCoefficientMatroid F E r)
    (hp : P.native = M) (hq : Q.native = M) :
    (∃ t : E → Fˣ, t • Q = P) ↔ ∀ R : BasisQuadrangle M, R.Nondegenerate →
      crossRatio L (ofRep P hp) R = crossRatio L (ofRep Q hq) R :=
  eq_iff.symm.trans (eq_iff_ratios L _ _)

end WeakRescalingClasses

namespace RescalingClasses

/-- Forget the long relations. The resulting weak orbit retains the
same coefficients, viewed in the enlarged target. -/
def toWeak (a : RescalingClasses M r F) : WeakRescalingClasses M r F :=
  map (LongNull.inclusion F) a

theorem toWeak_ofRep (P : StrongCoefficientMatroid F E r) (hp : P.native = M) :
    toWeak (ofRep P hp) = WeakRescalingClasses.ofRep P.toWeak
      ((StrongCoefficientMatroid.native_toWeak P).trans hp) := by
  rw [toWeak,map_ofRep,WeakRescalingClasses.ofRep,eq_iff]
  refine ⟨1,?_⟩
  rw [one_smul]
  apply StrongCoefficientMatroid.toWeak_injective
  rw [StrongCoefficientMatroid.toWeak_map,LongNull.toWeak]
  rfl

theorem toWeak_map (f : Hom F G) (a : RescalingClasses M r F) :
    (map f a).toWeak = WeakRescalingClasses.map f a.toWeak := by
  unfold toWeak WeakRescalingClasses.map WeakRescalingClasses.push
  rw [← map_comp,← map_comp]
  rfl

theorem toWeak_injective : Function.Injective (toWeak (M := M) (r := r) (F := F)) := by
  intro a b
  induction a using Quotient.inductionOn with
  | _ P =>
    induction b using Quotient.inductionOn with
    | _ Q =>
      change toWeak (ofRep P.val P.property) = toWeak (ofRep Q.val Q.property) →
        ofRep P.val P.property = ofRep Q.val Q.property
      rw [toWeak_ofRep,toWeak_ofRep,WeakRescalingClasses.eq_iff,eq_iff]
      rintro ⟨t,ht⟩
      exact ⟨t,StrongCoefficientMatroid.toWeak_injective
        ((StrongCoefficientMatroid.toWeak_smul _ _).trans ht)⟩

/-- Descent of an orbit is exactly descent of any one weak representative. -/
theorem mem_range_toWeak (P : WeakCoefficientMatroid F E r) (hp : P.native = M) :
    WeakRescalingClasses.ofRep P hp ∈ Set.range (toWeak (M := M) (r := r) (F := F)) ↔
      P.Long := by
  constructor
  · rintro ⟨a,ha⟩
    induction a using Quotient.inductionOn with
    | _ q =>
      change (ofRep q.val q.property).toWeak = _ at ha
      rw [toWeak_ofRep,WeakRescalingClasses.eq_iff] at ha
      obtain ⟨t,ht⟩ := ha
      exact (WeakCoefficientMatroid.long_smul P t).mp ⟨q.val,ht.symm⟩
  rintro ⟨Q,rfl⟩
  exact ⟨ofRep Q ((StrongCoefficientMatroid.native_toWeak Q).symm.trans hp),toWeak_ofRep _ _⟩

theorem holonomy_toWeak {x : E} (a : RescalingClasses M r F) (p : Path M x x) :
    WeakRescalingClasses.holonomy L a.toWeak p = holonomy L a p :=
  holonomy_map L a p (LongNull.inclusion F)

theorem tract_eq_iff_ratios (a b : RescalingClasses M r F) :
    a = b ↔ ∀ Q : BasisQuadrangle M, Q.Nondegenerate → crossRatio L a Q = crossRatio L b Q := by
  rw [← toWeak_injective.eq_iff,WeakRescalingClasses.eq_iff_ratios L]
  simp only [WeakRescalingClasses.crossRatio,holonomy_toWeak,crossRatio]

end RescalingClasses
end Applications.Matroid
