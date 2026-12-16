import Applications.Matroid.SeparatedRelations
import Applications.Matroid.ThreeTermExchange

/-! # Restricting three-term coordinates to one basis component -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Set Coefficients
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r : ℕ} {p : PluckerCoordinates F E r} {B : Set E}

open Classical in
/-- Keep the original values on bases reachable from B and zero all others. -/
def component (hb : p.IsBase B) : PluckerCoordinates F E r where
  toFun x := if BasisPath p.IsBase B (range x) then p x else 0
  nonzero := by
    obtain ⟨x,rfl,hx⟩ := hb
    exact ⟨x, by rw [ite_eq_left (BasisPath.refl ⟨x,rfl,hx⟩)]; exact hx⟩
  repeated x i j h e := by simp [p.repeated x i j h e]
  swap x i j h := by
    simp only [(Equiv.swap i j).surjective.range_comp, p.swap x i j h, mul_ite, mul_zero]

theorem component_eq (hb : p.IsBase B) {x : Fin r → E}
    (path : BasisPath p.IsBase B (range x)) : component hb x = p x := by
  simp [component,path]

theorem component_isBase_iff (hb : p.IsBase B) (D : Set E) :
    (component hb).IsBase D ↔ BasisPath p.IsBase B D := by
  constructor
  · rintro ⟨x,rfl,hx⟩
    by_contra hn
    simp [component,hn] at hx
  · intro path
    obtain ⟨x,rfl,hx⟩ := path.finish
    exact ⟨x,rfl,by rw [component_eq hb path]; exact hx⟩

/-- Distinct basis components have at least m labels on either side
of the symmetric difference. -/
def ComponentGap (p : PluckerCoordinates F E r) (m : ℕ) : Prop :=
  ∀ ⦃A D⦄, p.IsBase A → p.IsBase D → (D \ A).ncard < m → BasisPath p.IsBase A D

theorem ThreeTerm.componentGap (hp : p.ThreeTerm) : p.ComponentGap 3 :=
  fun _ _ ha hd hlt ↦ hp.basisPath ha hd (by omega)

section Relation
variable {n m : ℕ} {q : PluckerCoordinates F E (n+1)}
  {x : Fin (n+2) → E} {y : Fin n → E}

theorem null_of_no_deletion
    (hn : ¬ ∃ j : Fin (n+2), q.IsBase (range (x ∘ j.succAbove))) :
    NullFamily (q.relationTerms x y) := by
  have he : q.relationTerms x y = fun _ ↦ 0 := by
    funext j
    have hz : q (x ∘ j.succAbove) = 0 := by
      by_contra h
      exact hn ⟨j,⟨_,rfl,h⟩⟩
    simp [relationTerms,hz]
  rw [he]
  exact nullFamily_zero

theorem ComponentGap.relationTerms (hg : q.ComponentGap m) (hm : 2 ≤ m)
    (hd : (range x \ range y).ncard ≤ m) (hb : q.IsBase B)
    {j : Fin (n+2)} (path : BasisPath q.IsBase B (range (x ∘ j.succAbove))) :
    (component hb).relationTerms x y = q.relationTerms x y := by
  have hs : range (x ∘ j.succAbove) ⊆ range x := range_comp_subset_range _ _
  apply relationTerms_eq_of_bound hm hd hs
  intro z hlt
  by_cases hz : q z = 0
  · simp [component,hz]
  have back := hg ((q.isBase_range z).mpr hz) path.finish hlt
  exact component_eq hb (path.trans back.symm)

theorem ComponentGap.component_null (hg : q.ComponentGap m) (hm : 2 ≤ m)
    (hd : (range x \ range y).ncard ≤ m) (hb : q.IsBase B)
    (h : NullFamily (q.relationTerms x y)) : NullFamily ((component hb).relationTerms x y) := by
  by_cases hn : ∃ j : Fin (n+2), (component hb).IsBase (range (x ∘ j.succAbove))
  · obtain ⟨j,hj⟩ := hn
    rw [hg.relationTerms hm hd hb ((component_isBase_iff hb _).mp hj)]
    exact h
  exact null_of_no_deletion hn

end Relation

theorem ThreeTerm.component_threeTerm (hp : p.ThreeTerm) (hb : p.IsBase B) :
    (component hb).ThreeTerm := by
  cases r with
  | zero => trivial
  | succ n =>
    exact fun x y hd ↦ hp.componentGap.component_null (by decide) hd.le hb (hp x y hd)

theorem ThreeTerm.component_weak (hp : p.ThreeTerm) (hb : p.IsBase B) :
    (component hb).Weak := by
  refine ⟨?_,hp.component_threeTerm hb⟩
  simpa only [_root_.Matroid.ExchangeProperty, component_isBase_iff] using
    hp.localExchange.component_exchange B

end Applications.Matroid.PluckerCoordinates
