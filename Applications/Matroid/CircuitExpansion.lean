import Applications.Matroid.FundamentalRows

/-! # Bounded expansions by fundamental circuits -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid
open Coefficients Function Set FundamentalRows
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {M : _root_.Matroid E} {X : Set (E → F)} {A B D K : Set E} {x y z : E}
  {u : E → F} {m : ℕ}

/-- At every pivot x, the term u(x) is opposed by the contributions
u(y) C_y(x) of normalized fundamental circuits outside the basis.
The cutoff counts the pivot as well as the outside labels. -/
def CircuitExpansion [Fintype E] (M : _root_.Matroid E) (X : Set (E → F)) (m : ℕ) : Prop :=
  ∀ B, M.IsBase B → ∀ u ∈ X, (support u \ B).ncard < m →
    ∀ x ∈ B, NullFamily (fun y => u y * row M X B x y)

namespace CircuitExpansion

open Classical in
theorem terms (M : _root_.Matroid E) (X : Set (E → F)) (hx : x ∈ B) (u : E → F) (y : E) :
    u y * row M X B x y =
      if y = x then u x else if y ∈ B then 0 else
        Tract.epsilon * (u y * column M X B y x) := by
  by_cases he : y = x
  · simp [he,hx,row]
  by_cases hy : y ∈ B <;> simp [row,he,hy,mul_left_comm]

variable [Fintype E]
open Classical in
/-- At position x, the right summand holds u(x) and the left block holds
the opposite contributions from the normalized fundamental circuits. -/
def equation (M : _root_.Matroid E) (X : Set (E → F)) (B : Set E) (u : E → F)
    (x : E) : E ⊕ Unit → F :=
  Sum.elim (fun y => if y ∈ B then 0 else Tract.epsilon * (u y * column M X B y x))
    (fun _ => u x)

theorem equation_pivot (M : _root_.Matroid E) (X : Set (E → F)) (hx : x ∈ B) (u : E → F) :
    NullFamily (equation M X B u x) ↔ NullFamily (fun y => u y * row M X B x y) := by
  classical
  rw [← nullFamily_reindex (Equiv.swap (Sum.inl x) (Sum.inr ())) (equation M X B u x),
    ← nullFamily_pad (J := Unit) (fun y => u y * row M X B x y)]
  apply iff_of_eq; apply congrArg NullFamily
  funext i
  cases i with
  | inl y =>
    by_cases he : y = x
    · subst y; simp [equation,terms M X hx]
    simp [equation,Equiv.swap_apply_of_ne_of_ne,he,terms M X hx]
  | inr z => cases z; simp [equation,hx]

theorem equation_outside (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
    (hb : M.IsBase B) (hx : x ∉ B) (u : E → F) : NullFamily (equation M X B u x) := by
  classical
  have col (y : E) (hy : y ∉ B) : column M X B y x = if x = y then 1 else 0 := by
    obtain ⟨hv,hk⟩ := sig.spec (hb.fundCircuit_isCircuit (show y ∈ M.E by rw [hg]; trivial) hy)
    rw [column_eq sig hv hk]
    split
    · next he =>
      subst y
      exact div_self (show x ∈ support _ from hk.symm ▸ M.mem_fundCircuit _ _)
    · next he =>
      have h : x ∉ support (IsSignature.representative X (M.fundCircuit y B)) := by
        rw [hk]
        exact fun h => hx ((M.fundCircuit_subset_insert _ _ h).resolve_left he)
      simp [notMem_support.mp h]
  apply Tract.nullFamily_pair _ (show (Sum.inr () : E ⊕ Unit) ≠ Sum.inl x by simp)
  · simp [equation,hx,col x hx]
  rintro (y|z) h₁ h₂
  · by_cases hy : y ∈ B
    · simp [equation,hy]
    simp [equation,hy,col y hy,show x ≠ y by grind]
  · cases z; contradiction

theorem iff_equation (sig : IsSignature M.IsCircuit X) (hg : M.E = univ) :
    CircuitExpansion M X m ↔ ∀ B, M.IsBase B → ∀ u ∈ X, (support u \ B).ncard < m →
      ∀ x, NullFamily (equation M X B u x) := by
  constructor
  · intro h B hb u hu hm x
    by_cases hx : x ∈ B
    · exact (equation_pivot M X hx u).mpr (h B hb u hu hm x hx)
    exact equation_outside sig hg hb hx u
  exact fun h B hb u hu hm x hx => (equation_pivot M X hx u).mp (h B hb u hu hm x)


theorem of_rows (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
    (ho : OrthogonalUpTo X (rows M X) m) : CircuitExpansion M X m := by
  intro B hb u hu hm x hx
  apply ho u hu _ (row_mem X hb hx)
  rw [row_support sig hg hb hx]
  have hs : support u ∩ M.fundCocircuit x B ⊆ insert x (support u \ B) := by
    intro i hi
    have := M.fundCocircuit_subset_insert_compl _ _ hi.2
    grind
  exact (ncard_le_ncard hs).trans ((ncard_insert_le _ _).trans hm)

/-- Testing one outside label imposes no consistency between bases. -/
theorem two (sig : IsSignature M.IsCircuit X) : CircuitExpansion M X 2 := by
  classical
  intro B hb u hu hm x hx
  have hc := (sig.supports _).mp (mem_image_of_mem support hu)
  obtain ⟨y,hy,hyB⟩ := not_subset.mp (show ¬ support u ⊆ B from
    fun hs => hc.not_indep (hb.indep.subset hs))
  have hs : support u ⊆ insert y B := by
    intro i hi
    by_cases h : i ∈ B
    · exact Or.inr h
    exact Or.inl ((ncard_le_one_iff (Set.toFinite _)).mp (by omega : (support u \ B).ncard ≤ 1)
      ⟨hi,h⟩ ⟨hy,hyB⟩)
  have he := hc.eq_fundCircuit_of_subset hb.indep hs
  have hn : x ≠ y := ne_of_mem_of_not_mem hx hyB
  refine (Tract.nullFamily_pair_iff _ hn ?_).mpr ?_
  · intro i hix hiy
    by_cases hi : i ∈ B
    · simp [row,hi,hix]
    have hz : u i = 0 := by
      by_contra hne
      exact hi ((hs hne).resolve_left hiy)
    rw [hz,zero_mul]
  · rw [terms M X hx,terms M X hx,ite_eq_left rfl,ite_eq_right hn.symm,
      ite_eq_right hyB,column_eq sig hu he,mul_div_cancel₀ _ (show u y ≠ 0 from hy)]

private theorem scaled {v : E → F} (a : Fˣ)
    (h : NullFamily (fun i => u i * v i)) : NullFamily (fun i => u i * (a.val * v i)) := by
  simpa only [NullFamily,Multiset.map_map,comp_def,mul_left_comm a.val] using
    Tract.scale a (show IsNull (Finset.univ.val.map (fun i => u i * v i)) from h)

variable (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
  (h : CircuitExpansion M X m) (hm : 3 ≤ m)
include sig hg h hm

/-- Across one exchange, every old fundamental circuit has at most
two labels outside the new basis. -/
private theorem step (hb : M.IsBase B) (hx : x ∈ B) (hd : M.IsBase D) (hz : z ∈ D)
    (he : M.fundCocircuit z D = M.fundCocircuit x B) (i : E) (hs : B ⊆ insert i D) :
    ∃ a : Fˣ, row M X D z = fun y => a.val * row M X B x y := by
  refine eq_scaled sig hg hb hx ((row_support sig hg hd hz).trans he) ?_
  intro y _ _ v hv hc
  apply h D hd v hv _ z hz
  rw [hc]
  have hsub : M.fundCircuit y B \ D ⊆ {y,i} := by
    intro w hw
    have := M.fundCircuit_subset_insert _ _ hw.1
    grind
  exact lt_of_le_of_lt ((ncard_le_ncard hsub).trans (show ({y,i} : Set E).ncard ≤ 2 by simpa using ncard_insert_le y ({i} : Set E))) hm

private theorem compare {B : Set E} {x : E} (hb : M.IsBase B) (hx : x ∈ B) (hd : M.IsBase D) (hz : z ∈ D)
    (he : M.fundCocircuit z D = M.fundCocircuit x B) :
    ∃ a : Fˣ, row M X D z = fun y => a.val * row M X B x y := by
  by_cases hsub : B ⊆ D
  · exact step sig hg h hm hb hx hd hz he x (hsub.trans (subset_insert _ _))
  obtain ⟨i,hi⟩ := not_subset.mp hsub
  have aux : ∃ i ∈ B \ D, ∃ j ∈ D \ B, ∃ t ∈ insert j (B \ {i}),
      M.IsBase (insert j (B \ {i})) ∧
      M.fundCocircuit t (insert j (B \ {i})) = M.fundCocircuit x B := by
    by_cases hne : z = x
    · subst z
      obtain ⟨j,hj,hj'⟩ := hb.exchange hd (e := i) hi
      have hxb : x ∈ insert j (B \ {i}) := by grind
      refine ⟨i,hi,j,hj,x,hxb,hj',?_⟩
      symm
      apply (_root_.Matroid.fundCocircuit_isCocircuit hx hb).isCircuit.eq_fundCircuit_of_subset
        hj'.compl_isBase_dual.indep
      have h₁ := M.fundCocircuit_subset_insert_compl x B
      have h₂ := M.fundCocircuit_subset_insert_compl x D
      rw [he] at h₂
      intro w hw
      have := h₁ hw
      have := h₂ hw
      grind
    have hzk := M.mem_fundCocircuit z D
    rw [he] at hzk
    have e := exchange_of_mem hb hx hzk hne
    have hxd : x ∉ D := by
      have hxk := M.mem_fundCocircuit x B
      rw [← he] at hxk
      exact ((M.fundCocircuit_subset_insert_compl _ _ hxk).resolve_left (Ne.symm hne)).2
    exact ⟨x,⟨hx,hxd⟩,z,⟨hz,e.fresh⟩,z,mem_insert _ _,e.target,
      (e.common_tail e.reverse (by have := e.fresh; ext; grind)).symm⟩
  obtain ⟨a,ha,b,hb',t,ht,hb'',he'⟩ := aux
  obtain ⟨c,hc⟩ := step sig hg h hm hb hx hb'' ht he' a (by intro w hw; grind)
  obtain ⟨d,hd'⟩ := compare hb'' ht hd hz (he.trans he'.symm)
  exact ⟨d*c,by rw [hd',hc]; simp [mul_assoc]⟩
termination_by (D \ B).ncard
decreasing_by exact PluckerCoordinates.gap_decreases (Set.toFinite _) ha hb'

theorem rows_of_expansion : OrthogonalUpTo X (rows M X) m := by
  rintro u hu _ ⟨B,hb,x,hx,a,rfl⟩ hm'
  apply scaled
  have hk := _root_.Matroid.fundCocircuit_isCocircuit hx hb
  have hc := (sig.supports _).mp (mem_image_of_mem support hu)
  have he : support (fun i => a.val * row M X B x i) = M.fundCocircuit x B := by
    rw [← row_support sig hg hb hx]
    ext; simp [mem_support,a.ne_zero]
  rw [he] at hm'
  by_cases hn : (support u ∩ M.fundCocircuit x B).Nonempty
  case neg =>
    have hz : (fun i => u i * row M X B x i) = fun _ => 0 := by
      funext i
      by_contra hh
      exact hn ⟨i,left_ne_zero_of_mul hh,
        (row_support sig hg hb hx).subset (right_ne_zero_of_mul hh)⟩
    rw [hz]
    exact nullFamily_zero
  obtain ⟨z,hz⟩ := hn
  obtain ⟨A,D,_,hd,_,hzd,hC,hK,heq⟩ := compatible_bases hc hk hz
  obtain ⟨b,hb'⟩ := compare sig hg h hm hd hzd hb hx hK
  rw [hb']
  apply scaled
  apply h D hd u hu _ z hzd
  have hs : support u ⊆ insert z A := hC.symm ▸ M.fundCircuit_subset_insert z A
  have ht : support u \ D ⊂ support u ∩ M.fundCocircuit x B := by
    refine ⟨?_,fun hsub => (hsub hz).2 hzd⟩
    rw [← heq]
    exact sdiff_subset_sdiff hs sdiff_subset
  exact lt_of_lt_of_le (ncard_lt_ncard ht (Set.toFinite _)) hm'

omit h in
theorem iff_rows : CircuitExpansion M X m ↔ OrthogonalUpTo X (rows M X) m :=
  ⟨fun he => rows_of_expansion sig hg he hm,of_rows sig hg⟩

end CircuitExpansion
end Applications.Matroid
