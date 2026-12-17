import Applications.Matroid.SignatureRatios

/-! # Cocircuit signatures from fundamental circuits -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.FundamentalRows
open Coefficients Function Set IsSignature
variable {E F : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {M : _root_.Matroid E} {X Y : Set (E → F)} {A B K : Set E} {x y : E}
  {v u : E → F}

/-- Normalize the fundamental circuit at the entering label. -/
def column (M : _root_.Matroid E) (X : Set (E → F)) (B : Set E) (y x : E) : F :=
  let u := representative X (M.fundCircuit y B)
  u x / u y

open Classical in
/-- The pivot is one, all other basis positions vanish, and each outside
entry is read from a normalized fundamental circuit. -/
def row (M : _root_.Matroid E) (X : Set (E → F)) (B : Set E) (x y : E) : F :=
  if y ∈ B then (if y = x then 1 else 0) else Tract.epsilon * column M X B y x

/-- Take all unit multiples before testing proportionality. -/
def rows (M : _root_.Matroid E) (X : Set (E → F)) : Set (E → F) :=
  {v | ∃ B, M.IsBase B ∧ ∃ x ∈ B, ∃ a : Fˣ, v = fun y => a.val * row M X B x y}

theorem row_mem (X : Set (E → F)) (hb : M.IsBase B) (hx : x ∈ B) :
    row M X B x ∈ rows M X := ⟨B,hb,x,hx,1,by simp⟩

omit [NullRelation F] [Tract F] in
theorem column_eq (sig : IsSignature M.IsCircuit X) (hu : u ∈ X)
    (hc : support u = M.fundCircuit y B) (x : E) :
    column M X B y x = u x / u y := by
  have h := (sig.supports _).mp (show M.fundCircuit y B ∈ support '' X from ⟨u,hu,hc⟩)
  obtain ⟨hv,hk⟩ := sig.spec h
  obtain ⟨a,ha⟩ := sig.proportional _ hv _ hu (hk.trans hc.symm)
  simp [column,ha,mul_div_mul_left _ _ a.ne_zero]

omit [NullRelation F] [Tract F] in
theorem normalized (sig : IsSignature M.IsCircuit X) (hb : M.IsBase B) (hy : y ∈ M.E \ B) :
    column M X B y ∈ X ∧ column M X B y y = 1 := by
  obtain ⟨hu,hc⟩ := sig.spec (hb.fundCircuit_isCircuit hy.1 hy.2)
  have hn : representative X (M.fundCircuit y B) y ≠ 0 :=
    show y ∈ support _ from hc.symm ▸ M.mem_fundCircuit _ _
  refine ⟨?_,div_self hn⟩
  convert sig.scale _ hu (Units.mk0 _ hn)⁻¹ using 1
  funext i
  rw [column_eq sig hu hc,div_eq_mul_inv]
  exact mul_comm _ _

theorem row_support (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
    (hb : M.IsBase B) (hx : x ∈ B) : support (row M X B x) = M.fundCocircuit x B := by
  classical
  ext y
  by_cases hy : y ∈ B
  · have he : y ∈ M.fundCocircuit x B ↔ y = x := by
      have := M.fundCocircuit_inter_eq hx
      rw [← mem_singleton_iff,← this,mem_inter_iff,and_iff_left hy]
    simp [mem_support,row,hy,he]
  obtain ⟨hu,hc⟩ := sig.spec (hb.fundCircuit_isCircuit (show y ∈ M.E by rw [hg]; trivial) hy)
  have hn : y ∈ support _ := hc.symm ▸ M.mem_fundCircuit y B
  rw [hb.mem_fundCocircuit_iff_mem_fundCircuit,← hc]
  simp [mem_support,row,hy,column,Tract.epsilon_ne_zero,show _ ≠ (0 : F) from hn]

theorem exchange_of_mem (hb : M.IsBase B) (hx : x ∈ B)
    (hy : y ∈ M.fundCocircuit x B) (hne : y ≠ x) :
    Exchange M B (insert y (B \ {x})) x y := by
  obtain ⟨he,hf⟩ := (M.fundCocircuit_subset_insert_compl _ _ hy).resolve_left hne
  have hc := hb.mem_fundCocircuit_iff_mem_fundCircuit.mp hy
  rw [hb.indep.mem_fundCircuit_iff (by rwa [hb.closure_eq]) hf] at hc
  have ht := hb.exchange_isBase_of_indep' hx hf hc
  rw [← insert_sdiff_singleton_comm hne] at ht
  exact ⟨hb,ht,hx,hf,rfl⟩

theorem rows_scale (hv : v ∈ rows M X) (a : Fˣ) :
    (fun i => a.val * v i) ∈ rows M X := by
  obtain ⟨B,hb,x,hx,c,rfl⟩ := hv
  exact ⟨B,hb,x,hx,a*c,by simp [mul_assoc]⟩

theorem supports (sig : IsSignature M.IsCircuit X) (hg : M.E = univ) (K : Set E) :
    K ∈ support '' rows M X ↔ M.IsCocircuit K := by
  constructor
  · rintro ⟨_,⟨B,hb,x,hx,a,rfl⟩,rfl⟩
    have he : support (fun i => a.val * row M X B x i) = support (row M X B x) := by
      ext; simp [mem_support,a.ne_zero]
    rw [he,row_support sig hg hb hx]
    exact _root_.Matroid.fundCocircuit_isCocircuit hx hb
  intro hk
  obtain ⟨x,hx⟩ := hk.isCircuit.nonempty
  obtain ⟨B,hb,hxB,rfl⟩ := exists_fundCocircuit hk hx
  exact ⟨_,row_mem X hb hxB,row_support sig hg hb hxB⟩

variable [Fintype E]

/-- A single row is determined by its support and orthogonality against
the fundamental circuits that meet it twice. -/
theorem eq_scaled (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
    (hb : M.IsBase B) (hx : x ∈ B) (hk : support v = M.fundCocircuit x B)
    (ho : ∀ y ∉ B, y ∈ M.fundCocircuit x B → ∀ u ∈ X, support u = M.fundCircuit y B →
      NullFamily (fun i => u i * v i)) :
    ∃ a : Fˣ, v = fun i => a.val * row M X B x i := by
  classical
  have hn : v x ≠ 0 := show x ∈ support v from hk.symm ▸ M.mem_fundCocircuit _ _
  refine ⟨Units.mk0 _ hn,?_⟩
  funext y
  change v y = v x * row M X B x y
  by_cases he : y = x
  · subst y; simp [row,hx]
  by_cases hy : y ∈ M.fundCocircuit x B
  · have e := exchange_of_mem hb hx hy he
    obtain ⟨hu,hc⟩ := sig.spec e.circuit
    rw [row,ite_eq_right e.fresh,column_eq sig hu hc]
    rw [mul_comm,← div_eq_iff hn]
    exact e.ratio_eq hc hk (ho y e.fresh hy _ hu hc)
  have hv : v y = 0 := by by_contra h; exact hy (hk.subset h)
  have hr : row M X B x y = 0 := by by_contra h; exact hy ((row_support sig hg hb hx).subset h)
  rw [hv,hr,mul_zero]

theorem scaled_of_pair (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
    (hb : M.IsBase B) (hx : x ∈ B) (hk : support v = M.fundCocircuit x B)
    (hv : v ∈ Y) (ho : OrthogonalUpTo X Y 2) :
    ∃ a : Fˣ, v = fun i => a.val * row M X B x i := by
  apply eq_scaled sig hg hb hx hk
  intro y hy hy' u hu hc
  have e := exchange_of_mem hb hx hy' (ne_of_mem_of_not_mem hx hy).symm
  apply ho _ hu _ hv
  rw [hc,hk,e.inter,ncard_pair e.ne]

omit [Fintype E] [NullRelation F] [Tract F] in
theorem proportional {f g w : E → F} {a b : Fˣ}
    (ha : f = fun i => a.val * w i) (hb : g = fun i => b.val * w i) :
    ∃ c : Fˣ, f = fun i => c.val * g i := by
  refine ⟨a * b⁻¹,?_⟩
  rw [ha,hb]
  funext i
  rw [Units.val_mul,mul_assoc,← mul_assoc (↑b⁻¹ : F),← Units.val_mul,inv_mul_cancel,
    Units.val_one,one_mul]

theorem signature (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
    (ho : OrthogonalUpTo X (rows M X) 2) : IsSignature M.IsCocircuit (rows M X) where
  supports := supports sig hg
  scale _ hv := rows_scale hv
  proportional v hv w hw he := by
    have hk := (supports sig hg _).mp (mem_image_of_mem support hw)
    obtain ⟨x,hx⟩ := hk.isCircuit.nonempty
    obtain ⟨B,hb,hx,hk⟩ := exists_fundCocircuit hk hx
    obtain ⟨a,ha⟩ := scaled_of_pair sig hg hb hx (he.trans hk) hv ho
    obtain ⟨b,hh⟩ := scaled_of_pair sig hg hb hx hk hw ho
    exact proportional ha hh

theorem unique (hg : M.E = univ) (p : SignaturePair M X Y) : Y = rows M X := by
  ext v
  constructor
  · intro hv
    have hk := (p.cocircuits.supports _).mp (mem_image_of_mem support hv)
    obtain ⟨x,hx⟩ := hk.isCircuit.nonempty
    obtain ⟨B,hb,hx,hk⟩ := exists_fundCocircuit hk hx
    obtain ⟨a,ha⟩ := scaled_of_pair p.circuits hg hb hx hk hv p.orthogonal
    exact ⟨B,hb,x,hx,a,ha⟩
  rintro ⟨B,hb,x,hx,a,rfl⟩
  obtain ⟨hw,hk⟩ := p.cocircuits.spec (_root_.Matroid.fundCocircuit_isCocircuit hx hb)
  obtain ⟨b,hh⟩ := scaled_of_pair p.circuits hg hb hx hk hw p.orthogonal
  obtain ⟨c,hc⟩ := proportional (a := a) (w := row M X B x) rfl hh
  rw [hc]
  exact p.cocircuits.scale _ hw c

theorem iff_exists (sig : IsSignature M.IsCircuit X) (hg : M.E = univ)
    {m : ℕ} (hm : 2 ≤ m) :
    OrthogonalUpTo X (rows M X) m ↔ ∃! Y, IsSignature M.IsCocircuit Y ∧ OrthogonalUpTo X Y m := by
  have lower {Z} (h : OrthogonalUpTo X Z m) : OrthogonalUpTo X Z 2 :=
    fun u hu v hv hle => h u hu v hv (hle.trans hm)
  constructor
  · intro h
    exact ⟨_,⟨signature sig hg (lower h),h⟩,fun Y hY => unique hg ⟨sig,hY.1,lower hY.2⟩⟩
  rintro ⟨Y,⟨hY,ho⟩,_⟩
  rwa [← unique hg (show SignaturePair M X Y from ⟨sig,hY,lower ho⟩)]

end Applications.Matroid.FundamentalRows
