import Applications.Matroid.TrellisCloudRatio

/-! # A simple and cosimple code for every requested factor -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.MatroidSimpleTrellis
open Applications.Matroid FieldPlucker TrellisOrder SyndromeDecoder
open scoped Classical _root_.Matroid

/-- A client can forget the construction parameters and retain both optima. -/
theorem arbitrary (k : ℕ) :
    ∃ (E : Type) (_ : Fintype E) (r w : ℕ) (v : E → Fin r → Bit),
      IsSimple (coordinateMatroid (dependencySpace v)) ∧
      IsSimple (coordinateMatroid (dependencySpace v))✶ ∧ Gap v w k := by
  let a := k+12
  let s := a+a
  let t := s+s+s+1
  obtain ⟨g,_,hm,hd,_⟩ := Cloud.quantitative (show 12 ≤ a by omega)
  refine ⟨Cloud.Label (s+s) t,inferInstance,_,_,Cloud.column (s+s) t,hm,hd,
    g.minimum,g.lower,g.upper,?_⟩
  intro p q hp hq
  obtain ⟨he,ht⟩ := g.ratio p q hp hq
  have hk : k ≤ 2^a := le_trans (by omega : k ≤ a) Nat.lt_two_pow_self.le
  exact ⟨he,fun layout fee => lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) (ht layout fee)⟩

theorem width_121 : Gap (Cloud.column 48 73) 121 4096 :=
  (Cloud.quantitative (a := 12) (by decide)).1

end Examples.MatroidSimpleTrellis
