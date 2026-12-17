import Applications.Matroid.CrossRatioObservation
import Examples.MatroidRescalingClasses
import Examples.MatroidStabilizer
import Mathlib.Combinatorics.Matroid.Sum

/-! # Ordered four-point ratios and a disconnected rank-three example -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidQuadrangleRatios
open Set Applications.Matroid Coefficients Quadrangles RescalingClasses
open MatroidRescaling MatroidStabilizer
variable {F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]

section Four
open MatroidUniversalIdyll MatroidFourPoint MatroidRescalingClasses FourPoint

private theorem pair {i j : Fin 4} (h : i ≠ j) : M.IsBase {i,j} := by
  have he : range ![i,j] = ({i,j} : Set (Fin 4)) := by ext; simp [or_comm]
  rw [← he]
  exact two_uniform i j h

private def preferred (b d : Fin 4) (S : Set (Fin 4)) : Fin 2 → Fin 4 := by
  classical
  exact ![if 0 ∈ S then 0 else b,if 2 ∈ S then 2 else d]

def listing (b d : Fin 4) : BasisListing M 2 := by
  classical
  let L : BasisListing M 2 := rank ▸ (BasisListing.exists_listing M).some
  let v := preferred b d
  let t := fun S ↦ if range (v S) = S then v S else L.tuple S
  have ht {S} (h : M.IsBase S) : range (t S) = S := by
    unfold t
    split
    · assumption
    exact L.image h
  refine ⟨t,?_,ht⟩
  intro S h
  apply (MatroidCoefficients.fourCoordinates 2).injective_of_isBase_range
  change M.IsBase (range (t S))
  rwa [ht h]

private theorem listed_pair {a c b d : Fin 4} (h : preferred b d {a,c} = ![a,c]) :
    (listing b d).tuple {a,c} = ![a,c] := by
  have he : range ![a,c] = ({a,c} : Set (Fin 4)) := by ext; simp [or_comm]
  simp only [listing,h,he,ite_true]

private theorem recover (b d : Fin 4) (h : b ≠ 0 ∧ b ≠ 2 ∧ d ≠ 0 ∧ d ≠ 2 ∧ b ≠ d) :
    ∃ Q : BasisQuadrangle M, Q.Nondegenerate ∧
      ∀ (P : StrongCoefficientMatroid F (Fin 4) 2) (hP : P.native = M),
        some (RescalingClasses.crossRatio (listing b d) (ofRep P hP) Q).val =
          P.crossRatio 0 b 2 d := by
  have ha : replace ({0,d} : Set (Fin 4)) 0 b = {b,d} := by ext; simp; grind
  have hc : replace ({0,d} : Set (Fin 4)) d 2 = {0,2} := by ext; simp; grind
  have hd : replace ({b,d} : Set (Fin 4)) d 2 = {b,2} := by ext; simp; grind
  let Q : BasisQuadrangle M :=
    ⟨{0,d},0,d,b,2,pair (by grind),
      ⟨by simp,by simp; grind,by rw [ha]; exact pair (by grind)⟩,
      ⟨by simp,by simp; grind,by rw [hc]; exact pair (by decide)⟩,by
        rw [ha]
        exact ⟨by simp,by simp; grind,by rw [hd]; exact pair (by grind)⟩⟩
  refine ⟨Q,?_,?_⟩
  · have he : replace ({0,d} : Set (Fin 4)) 0 2 = {2,d} := by ext; simp; grind
    have hf : replace ({0,d} : Set (Fin 4)) d b = {0,b} := by ext; simp; grind
    exact ⟨⟨Q.first.inside,Q.second.outside,he.symm ▸ pair (by grind)⟩,
      ⟨Q.second.inside,Q.first.outside,hf.symm ▸ pair (by grind)⟩⟩
  have hB : (listing b d).tuple {0,d} = ![0,d] := listed_pair (by simp [preferred])
  have hA : (listing b d).tuple {b,d} = ![b,d] := listed_pair (by simp [preferred]; grind)
  have hC : (listing b d).tuple {0,2} = ![0,2] := listed_pair (by simp [preferred])
  have hD : (listing b d).tuple {b,2} = ![b,2] := listed_pair (by simp [preferred])
  intro P hP
  induction P using Quotient.inductionOn with
  | _ p =>
    have hn : Full p.val := (uniform_iff_full p.property.weak).mp ((uniform_iff _).mpr hP)
    change some ((p.val ((listing b d).tuple Q.D) / p.val ((listing b d).tuple Q.A)) *
      (p.val ((listing b d).tuple Q.C) / p.val ((listing b d).tuple Q.B))⁻¹) =
        p.val.crossRatio 0 b 2 d
    simp only [BasisQuadrangle.D,BasisQuadrangle.A,BasisQuadrangle.C,Q,ha,hc,hd,hB,hA,hC,hD]
    rw [PluckerCoordinates.crossRatio,PluckerCoordinates.ratio,
      ite_eq_right (mul_ne_zero (hn 0 2 (by decide)) (hn b d (by grind))),inv_div,
      div_mul_div_comm,mul_comm,mul_comm (p.val ![b,d])]

theorem ordered_pair :
    ∃ Q R : BasisQuadrangle M, Q.Nondegenerate ∧ R.Nondegenerate ∧
      ∀ a : RescalingClasses M 2 F,
        (some (RescalingClasses.crossRatio (listing 1 3) a Q).val,
         some (RescalingClasses.crossRatio (listing 3 1) a R).val) =
          NullPair.observe (strongPairEquiv (fourOrbits a)) := by
  obtain ⟨Q,hQ,h⟩ := recover (F := F) 1 3 (by decide)
  obtain ⟨R,hR,k⟩ := recover (F := F) 3 1 (by decide)
  refine ⟨Q,R,hQ,hR,?_⟩
  intro a
  induction a using Quotient.inductionOn with
  | _ P =>
    change (some (RescalingClasses.crossRatio _ (ofRep P.val P.property) Q).val,
      some (RescalingClasses.crossRatio _ (ofRep P.val P.property) R).val) = _
    rw [h,k]
    exact strongPairEquiv_apply ((uniform_iff _).mpr P.property)

end Four

section Sum
abbrev N := mixed.native.sum (line 1).native
abbrev left := Sum.inl (β := Fin 2) (α := Fin 4)
abbrev right := Sum.inr (β := Fin 2) (α := Fin 4)

theorem bases_iff (S : Set (Fin 4 ⊕ Fin 2)) :
    N.IsBase S ↔ ∃ i ≠ (0 : Fin 4), i ≠ 3 ∧ ∃ j, S = {left i,left 3,right j} := by
  rw [_root_.Matroid.sum_isBase_iff,mixed_bases]
  constructor
  · rintro ⟨h,k⟩
    change (MatroidCoefficients.lineCoordinates 1).IsBase _ at k
    rw [MatroidCoefficients.lineCoordinates,PluckerCoordinates.rankOne_isBase] at k
    obtain ⟨j,_,hj⟩ := k
    have aux (i : Fin 4) (hi : Sum.inl ⁻¹' S = ({i,3} : Set (Fin 4))) :
        S = {left i,left 3,right j} := by
      ext x
      cases x with
      | inl x =>
        have := Set.ext_iff.mp hi x
        simp [left,right] at this ⊢
        exact this
      | inr x =>
        have := Set.ext_iff.mp hj x
        simp [left,right] at this ⊢
        exact this
    exact h.elim (fun he ↦ ⟨1,by decide,by decide,j,aux 1 he⟩)
      (fun he ↦ ⟨2,by decide,by decide,j,aux 2 he⟩)
  rintro ⟨i,hi,hi',j,rfl⟩
  have hl : Sum.inl ⁻¹' ({left i,left 3,right j} : Set _) = ({i,3} : Set (Fin 4)) := by
    ext; simp [left,right]
  have hr : Sum.inr ⁻¹' ({left i,left 3,right j} : Set _) = ({j} : Set (Fin 2)) := by
    ext; simp [left,right]
  rw [hl,hr]
  exact ⟨by fin_cases i <;> simp_all,line_basis j⟩

theorem ground : N.E = univ := by
  rw [N,_root_.Matroid.sum_ground,mixed.native_ground,(line 1).native_ground]
  ext z
  cases z <;> simp

theorem isolated : N.IsLoop (left 0) ∧ N.IsColoop (left 3) := by
  rw [_root_.Matroid.isLoop_iff_forall_notMem_isBase (by rw [ground]; trivial),
    _root_.Matroid.isColoop_iff_forall_mem_isBase]
  constructor
  · intro S h
    obtain ⟨i,hi,_,j,rfl⟩ := (bases_iff _).mp h
    simp [left,right,hi.symm]
  intro S h
  obtain ⟨i,_,_,j,rfl⟩ := (bases_iff _).mp h
  simp

private theorem partners (S : Set (Fin 4 ⊕ Fin 2)) (h : N.IsBase S) :
    (left 1 ∈ S ↔ left 2 ∉ S) ∧ (right 0 ∈ S ↔ right 1 ∉ S) := by
  obtain ⟨i,hi,hk,j,rfl⟩ := (bases_iff _).mp h
  simp [left,right]
  constructor <;> omega

/-- Each removable element has only one possible replacement. -/
theorem degenerate (Q : BasisQuadrangle N) : ¬ Q.Nondegenerate := by
  rintro ⟨k,_⟩
  have h₁ := partners _ Q.base
  have h₂ := partners _ Q.first.base
  have h₃ := partners _ k.base
  have avoid := (_root_.Matroid.isLoop_iff_forall_notMem_isBase
    (M := N) (e := left 0) (by rw [ground]; trivial)).mp isolated.1
  have h₄ := avoid _ Q.first.base
  have h₅ := avoid _ k.base
  have h₆ := _root_.Matroid.isColoop_iff_forall_mem_isBase.mp isolated.2 Q.base
  have h₇ := Q.first.outside
  have h₈ := k.outside
  have hx : ∀ z : Fin 4 ⊕ Fin 2, z = left 0 ∨ z = left 1 ∨ z = left 2 ∨ z = left 3 ∨
      z = right 0 ∨ z = right 1 := by decide
  have := hx Q.x
  have := hx Q.y
  have := Q.right_ne
  simp only [mem_replace] at *
  grind

def square : BasisQuadrangle N := by
  let S : Set (Fin 4 ⊕ Fin 2) := {left 1,left 3,right 0}
  have h (i : Fin 4) (hi : i ≠ 0) (hj : i ≠ 3) (j) :
      N.IsBase {left i,left 3,right j} := (bases_iff _).mpr ⟨i,hi,hj,j,rfl⟩
  have he : replace S (left 1) (left 2) = {left 2,left 3,right 0} := by
    ext z; cases z <;> simp [S,left,right] ; grind
  have hf (i : Fin 4) : replace {left i,left 3,right 0} (right 0) (right 1) =
      {left i,left 3,right 1} := by
    ext z; cases z <;> simp [left,right]
  refine ⟨S,left 1,right 0,left 2,right 1,h 1 (by decide) (by decide) 0,
    ⟨by simp [S],by simp [S,left,right],by rw [he]; exact h 2 (by decide) (by decide) 0⟩,
    ⟨by simp [S],by simp [S,left,right],by unfold S; rw [hf]; exact h 1 (by decide) (by decide) 1⟩,
    ?_⟩
  rw [he]
  exact ⟨by simp,by simp [left,right],by rw [hf]; exact h 2 (by decide) (by decide) 1⟩

theorem rank_three : N.eRank.toNat = 3 := by
  rw [← KrasnerRecovery.base_ncard N square.base]
  change ({left 1,left 3,right 0} : Set (Fin 4 ⊕ Fin 2)).ncard = 3
  simp [left,right]

open PluckerBand.Realization StrongFoundation ExchangeNormalization

/-- The example has an actual quadrangle, but only the sign is needed
for multiplicative generation. -/
theorem signs_only {i : Fin N.eRank.toNat → Fin 4 ⊕ Fin 2} (hi : i ∈ bases N)
    (c : Choice N N.eRank.toNat) :
    (inclusion ground hi c).onUnits.range =
      Subgroup.closure {signUnit (UniversalIdyll ground hi)} := by
  rw [generated_by_ratios ground hi c.listing c]
  have he : {Q : BasisQuadrangle N | Q.Nondegenerate} = ∅ := eq_empty_of_forall_notMem degenerate
  simp [generators,he]

example [Band F] : Subsingleton (RescalingClasses N 3 F) := by
  let L : BasisListing N 3 := rank_three ▸ (BasisListing.exists_listing N).some
  exact ⟨fun a b ↦ (eq_iff_ratios L a b).mpr fun Q h ↦ (degenerate Q h).elim⟩

end Sum
end Examples.MatroidQuadrangleRatios
