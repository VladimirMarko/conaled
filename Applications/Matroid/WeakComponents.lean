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

theorem ThreeTerm.component_threeTerm (hp : p.ThreeTerm) (hb : p.IsBase B) :
    (component hb).ThreeTerm := by
  cases r with
  | zero => trivial
  | succ n =>
    intro x y hd
    by_cases hn : ∃ j : Fin (n+2), BasisPath p.IsBase B (range (x ∘ j.succAbove))
    · obtain ⟨j,path⟩ := hn
      have hs : range (x ∘ j.succAbove) ⊆ range x := range_comp_subset_range _ _
      refine (relationTerms_eq_of_near (q := component hb) (t := p) hd hs ?_).symm ▸ hp x y hd
      intro z hle
      by_cases hz : p z = 0
      · simp [component,hz]
      have back := hp.basisPath ((p.isBase_range z).mpr hz) path.finish hle
      exact component_eq hb (path.trans back.symm)
    have he : (component hb).relationTerms x y = fun _ ↦ 0 := by
      funext j
      have hz : component hb (x ∘ j.succAbove) = 0 := by
        by_contra h
        exact hn ⟨j,(component_isBase_iff hb _).mp ⟨_,rfl,h⟩⟩
      simp [relationTerms,hz]
    rw [he]
    exact nullFamily_zero

theorem ThreeTerm.component_weak (hp : p.ThreeTerm) (hb : p.IsBase B) :
    (component hb).Weak := by
  refine ⟨?_,hp.component_threeTerm hb⟩
  simpa only [_root_.Matroid.ExchangeProperty, component_isBase_iff] using
    hp.localExchange.component_exchange B

end Applications.Matroid.PluckerCoordinates
