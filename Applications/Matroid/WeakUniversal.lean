import Applications.Matroid.WeakIdyll
import Applications.Matroid.UniversalIdyll
import Applications.Matroid.ShortPlucker

/-! # Universal weak representations with fixed labelled support -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerBand.WeakRealization
open Coefficients Coefficients.Band Realization

variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Band F] [Tract F]

private theorem sign : negative (1 : F) = Tract.epsilon :=
  Tract.eq_epsilon (Band.null_pair 1)

private theorem ternary_iff {r : ℕ} (p : PluckerCoordinates F E r) :
    (∀ s, ternary p.toFun s → IsNull s) ↔ p.ThreeTerm := by
  cases r with
  | zero => simp [ternary,PluckerCoordinates.ThreeTerm]
  | succ n =>
    have he (x : Fin (n+2) → E) (y : Fin n → E) :
        terms p.toFun x y = p.relationTerms x y := by
      funext i
      rw [terms,sign,PluckerCoordinates.relationTerms]
    constructor
    · intro h x y hxy
      exact h _ ⟨x,y,hxy,by rw [he]⟩
    rintro h _ ⟨x,y,hxy,rfl⟩
    rw [he]
    exact h x y hxy

variable [Finite E] {M : _root_.Matroid E} {i j : Fin M.eRank.toNat → E}
  (hE : M.E = Set.univ) (hi : i ∈ bases M)

namespace Data
variable (q : Data i (bases M) F)

def point : PluckerCoordinates F E M.eRank.toNat :=
  let h := (satisfies_iff _ _ _).mp q.property.1
  ⟨q.val,⟨i,h.2.1.symm ▸ one_ne_zero⟩,h.2.2.1,fun x a b hab ↦ by
    rw [h.2.2.2.1 x a b hab,negative_eq_mul,sign,mul_comm]⟩

theorem support : (point q).IsBase = M.IsBase := by
  funext B
  apply propext
  constructor
  · rintro ⟨x,rfl,hx⟩
    exact of_not_not fun hn ↦ hx (((satisfies_iff _ _ _).mp q.property.1).1 x hn)
  intro h
  obtain ⟨x,_,rfl⟩ := KrasnerRecovery.base_tuple M h
  exact ⟨x,rfl,(q.property.2 x h).ne_zero⟩

theorem weak : (point q).Weak := by
  refine ⟨?_,(ternary_iff _).mp ((satisfies_iff _ _ _).mp q.property.1).2.2.2.2⟩
  rw [support]
  exact fun _ _ h k _ he ↦ h.exchange k he

include hE in
theorem native : (point q).native (weak q) = M := by
  apply _root_.Matroid.ext_isBase ((point q).native_ground (weak q) |>.trans hE.symm)
  intro B _
  rw [PluckerCoordinates.native_isBase,support]

end Data

def dataEquiv (hE : M.E = Set.univ) (hi : i ∈ bases M) :
    Data i (bases M) F ≃ {P : WeakCoefficientMatroid F E M.eRank.toNat // P.native = M} :=
  Equiv.ofBijective (fun q ↦ ⟨WeakCoefficientMatroid.mk (Data.point q) (Data.weak q),
    Data.native hE q⟩) (by
    constructor
    · intro p q he
      obtain ⟨u,hu⟩ := WeakCoefficientMatroid.mk_eq_mk.mp (congrArg Subtype.val he)
      have hv : (u : F) = 1 := by
        have h := congrArg (fun a : PluckerCoordinates F E M.eRank.toNat ↦ a i) hu
        change p.val i = (u : F) * q.val i at h
        rw [((satisfies_iff _ _ _).mp p.property.1).2.1,
          ((satisfies_iff _ _ _).mp q.property.1).2.1,mul_one] at h
        exact h.symm
      apply Subtype.ext
      funext x
      change Data.point p x = Data.point q x
      rw [hu,PluckerCoordinates.scale_apply,hv,one_mul]
    rintro ⟨P,hP⟩
    induction P using Quotient.inductionOn with
    | _ p =>
      have hb (x) : x ∈ bases M ↔ p.val x ≠ 0 := by
        change M.IsBase (Set.range x) ↔ _
        exact (iff_of_eq (congrArg (fun N : _root_.Matroid E ↦ N.IsBase (Set.range x)) hP.symm)).trans
          (p.val.isBase_range x)
      let u := (Units.mk0 _ ((hb i).mp hi))⁻¹
      let q := p.val.scale u
      have hq (x) : x ∈ bases M ↔ q x ≠ 0 := by simp [q,u.ne_zero,hb]
      have hn : q i = 1 := by simp [q,u,(hb i).mp hi]
      have hs : FreeBand.Satisfies (relations i (bases M)) q.toFun := by
        apply (satisfies_iff _ _ _).mpr
        refine ⟨fun x h ↦ of_not_not (mt (hq x).mpr h),hn,q.repeated,?_,
          (ternary_iff q).mpr (p.property.2.scale u)⟩
        intro x a b hab
        rw [q.swap x a b hab,negative_eq_mul,sign,mul_comm]
      refine ⟨⟨q.toFun,hs,fun x h ↦ isUnit_iff_ne_zero.mpr ((hq x).mp h)⟩,Subtype.ext ?_⟩
      exact WeakCoefficientMatroid.mk_eq_mk.mpr ⟨u,rfl⟩)

def classify (hE : M.E = Set.univ) (hi : i ∈ bases M) :
    Hom (Algebra i (bases M)) F ≃
      {P : WeakCoefficientMatroid F E M.eRank.toNat // P.native = M} :=
  (homEquiv i (bases M)).trans (dataEquiv hE hi)

include hi hE in
theorem nontrivial : Nontrivial (Algebra i (bases M)) := by
  let P := WeakCoefficientMatroid.mk (KrasnerRecovery.coordinates M)
    (KrasnerRecovery.coordinates_strong M).weak
  have hp : P.native = M := KrasnerRecovery.coordinates_native M hE
  let f := (classify hE hi).symm ⟨P,hp⟩
  exact ⟨0,1,fun h ↦ zero_ne_one (f.map_zero.symm.trans ((congrArg f h).trans f.map_one))⟩

/-- The hypotheses rule out collapse without identifying a trivial
presentation with a group with zero. -/
def Universal (_hE : M.E = Set.univ) (_hi : i ∈ bases M) := Algebra i (bases M)

instance : CommGroupWithZero (Universal hE hi) :=
  let _ := nontrivial hE hi
  group i (bases M)

instance : NullRelation (Universal hE hi) := inferInstanceAs (NullRelation (Algebra i (bases M)))
instance : Band (Universal hE hi) := inferInstanceAs (Band (Algebra i (bases M)))
instance : Tract (Universal hE hi) := tractOfBand _

def universal :
    {P : WeakCoefficientMatroid (Universal hE hi) E M.eRank.toNat // P.native = M} :=
  classify hE hi (Hom.id (Universal hE hi))

theorem universal_map (f : Hom (Universal hE hi) F) :
    WeakCoefficientMatroid.map f (universal hE hi).val = (classify hE hi f).val := rfl

theorem initial (P : WeakCoefficientMatroid F E M.eRank.toNat) (hP : P.native = M) :
    ∃! f : Hom (Universal hE hi) F, WeakCoefficientMatroid.map f (universal hE hi).val = P := by
  obtain ⟨f,hf⟩ := (classify hE hi).surjective ⟨P,hP⟩
  refine ⟨f,congrArg Subtype.val hf,fun g hg ↦ ?_⟩
  apply (classify hE hi).injective
  rw [hf]
  exact Subtype.ext hg

theorem hom_ext {f g : Hom (Universal hE hi) F}
    (h : WeakCoefficientMatroid.map f (universal hE hi).val =
      WeakCoefficientMatroid.map g (universal hE hi).val) : f = g :=
  (classify hE hi).injective (Subtype.ext h)

def pivot (hj : j ∈ bases M) : Hom (Universal hE hj) (Universal hE hi) :=
  (classify hE hj).symm (universal hE hi)

theorem pivot_universal (hj : j ∈ bases M) :
    WeakCoefficientMatroid.map (pivot hE hi hj) (universal hE hj).val =
      (universal hE hi).val :=
  congrArg Subtype.val (Equiv.apply_symm_apply (classify hE hj) (universal hE hi))

theorem pivot_inverse (hj : j ∈ bases M) :
    (pivot hE hi hj).comp (pivot hE hj hi) = Hom.id (Universal hE hi) := by
  apply hom_ext hE hi
  rw [WeakCoefficientMatroid.map_comp,pivot_universal,pivot_universal,WeakCoefficientMatroid.map_id]

/-- Lift the universal weak point to the short-generated ideal on its
own carrier. Initiality forces the composite to be the identity. -/
def liftShort : Hom (Universal hE hi) (ShortNull (Universal hE hi)) :=
  let p := ShortNull.weakEquiv.symm (universal hE hi).val
  (classify hE hi).symm ⟨p,by
    rw [← ShortNull.native_weakEquiv,show ShortNull.weakEquiv p = _ from
      Equiv.apply_symm_apply _ _]
    exact (universal hE hi).property⟩

theorem forget_liftShort :
    (ShortNull.forget _).comp (liftShort hE hi) = Hom.id (Universal hE hi) := by
  apply hom_ext hE hi
  rw [WeakCoefficientMatroid.map_comp,WeakCoefficientMatroid.map_id,universal_map,liftShort]
  rw [Equiv.apply_symm_apply]
  exact ShortNull.weakEquiv.apply_symm_apply _

theorem short_generated (s : Multiset (Universal hE hi)) :
    IsNull s ↔ ShortNull.Generated s := by
  refine ⟨fun h ↦ ?_,ShortNull.Generated.sound⟩
  have he : (fun x ↦ liftShort hE hi x) = @id (Universal hE hi) :=
    funext fun x ↦ congrArg (fun f : Hom (Universal hE hi) (Universal hE hi) ↦ f x)
      (forget_liftShort hE hi)
  have hn : ShortNull.Generated (F := Universal hE hi) (s.map (fun x ↦ liftShort hE hi x)) :=
    (liftShort hE hi).map_null h
  rwa [he,Multiset.map_id] at hn

theorem ternary_initial (P : WeakCoefficientMatroid F E M.eRank.toNat) (hP : P.native = M) :
    ∃! f : {f : Universal hE hi →*₀ F // ShortNull.Preserves f},
      ShortNull.weakMap f.val f.property (universal hE hi).val = P := by
  obtain ⟨f,hf,hu⟩ := initial hE hi P hP
  refine ⟨⟨f.toMonoidWithZeroHom,fun _ h _ ↦ f.map_null h⟩,
    (ShortNull.weakMap_hom f _).trans hf,?_⟩
  intro g hg
  let b : Hom (Universal hE hi) F :=
    { toMonoidWithZeroHom := g.val
      map_null := fun h ↦ ShortNull.map_generated _ g.property ((short_generated hE hi _).mp h) }
  exact Subtype.ext (congrArg Hom.toMonoidWithZeroHom
    (hu b ((ShortNull.weakMap_hom b _).symm.trans hg)))

end Applications.Matroid.PluckerBand.WeakRealization
