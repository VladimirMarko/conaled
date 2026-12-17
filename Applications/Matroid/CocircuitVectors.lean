import Applications.Matroid.CocircuitChart
import Applications.Matroid.ProjectiveRatios

/-! # Recovering weak Plücker coordinates from their cocircuit vectors -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.PluckerCoordinates
open Coefficients Set FieldPlucker Function
variable {F E : Type*} [CommGroupWithZero F] [NullRelation F] [Tract F]
  {r : ℕ} {p q : PluckerCoordinates F E r} {x y : E → F}

/-- All unit multiples of normalized basis replacements. Each vector
has its own scale. The family is empty in rank zero. -/
def cocircuitVectors (p : PluckerCoordinates F E r) : Set (E → F) :=
  {x | ∃ b, p b ≠ 0 ∧ ∃ (i : Fin r) (a : Fˣ), x = fun f ↦ a.val * replacementChart p b f i}

theorem replacement_mem {b : Fin r → E} (hb : p b ≠ 0) (i : Fin r) :
    (fun f ↦ replacementChart p b f i) ∈ p.cocircuitVectors :=
  ⟨b,hb,i,1,by simp⟩

theorem cocircuitVectors_support_of_bases {M : _root_.Matroid E}
    (hg : M.E = univ) (hs : ∀ A, M.IsBase A ↔ p.IsBase A) (K : Set E) :
    K ∈ support '' p.cocircuitVectors ↔ M.IsCocircuit K := by
  constructor
  · rintro ⟨_,⟨b,hb,i,a,rfl⟩,rfl⟩
    have he : support (fun f ↦ a.val * replacementChart p b f i) =
        support (fun f ↦ replacementChart p b f i) := by ext; simp [mem_support,a.ne_zero]
    rw [he,replacementChart_support_of_bases hg hs hb]
    exact _root_.Matroid.fundCocircuit_isCocircuit (mem_range_self i)
      ((hs _).mpr ((p.isBase_range _).mpr hb))
  intro hk
  obtain ⟨e,he⟩ := hk.isCircuit.nonempty
  obtain ⟨B,hB,heB,hK⟩ := exists_fundCocircuit hk he
  obtain ⟨b,rfl,hb⟩ := (hs _).mp hB
  obtain ⟨i,rfl⟩ := heB
  exact ⟨_,replacement_mem hb i,(replacementChart_support_of_bases hg hs hb i).trans hK.symm⟩

theorem cocircuitVectors_support [Finite E] (hp : p.Weak) (K : Set E) :
    K ∈ support '' p.cocircuitVectors ↔ (p.native hp).IsCocircuit K :=
  cocircuitVectors_support_of_bases (p.native_ground hp) (p.native_isBase hp) K

private theorem tail_presentation {n : ℕ} {p : PluckerCoordinates F E (n+1)}
    (hx : x ∈ p.cocircuitVectors) :
    ∃ (u : Fin n → E) (a : F), a ≠ 0 ∧ ∀ f, x f = a * p (Fin.cons f u) := by
  obtain ⟨b,hb,i,a,rfl⟩ := hx
  refine ⟨b ∘ i.succAbove,a.val / p (Fin.cons (b i) (b ∘ i.succAbove)),?_,?_⟩
  · rw [p.cons_delete]
    exact div_ne_zero a.ne_zero (mul_ne_zero (pow_ne_zero _ Tract.epsilon_ne_zero) hb)
  intro f
  simp only [replacementChart_eq_cons,div_mul_eq_mul_div,mul_div_assoc]

/-- Normalizing at any shared support label removes every choice of
basis, ordering and unit. -/
theorem cocircuit_ratio (hp : p.Weak) (hx : x ∈ p.cocircuitVectors)
    (hy : y ∈ p.cocircuitVectors) (hs : support x = support y)
    {e : E} (he : e ∈ support x) (f : E) : x f / x e = y f / y e := by
  cases r with
  | zero =>
    obtain ⟨_,_,i,_⟩ := hx
    exact Fin.elim0 i
  | succ n =>
    obtain ⟨u,a,ha,hxu⟩ := tail_presentation hx
    obtain ⟨v,b,hb,hyv⟩ := tail_presentation hy
    have he' : e ∈ support y := hs ▸ he
    rw [mem_support,hxu,mul_ne_zero_iff] at he
    rw [mem_support,hyv,mul_ne_zero_iff] at he'
    rw [hxu,hxu,hyv,hyv,mul_div_mul_left _ _ ha,mul_div_mul_left _ _ hb]
    apply ratio_eq_of_tail hp he.2 he'.2
    intro z hz
    by_contra hn
    have hxz : z ∈ support x := by rw [mem_support,hxu]; exact mul_ne_zero ha hn
    rw [hs,mem_support,hyv,mul_ne_zero_iff] at hxz
    exact (Fin.cons_injective_iff.mp (p.injective_of_ne_zero hxz.2)).1 hz

theorem cocircuit_proportional (hp : p.Weak) (hx : x ∈ p.cocircuitVectors)
    (hy : y ∈ p.cocircuitVectors) (hs : support x = support y) :
    ∃ a : Fˣ, x = fun f ↦ a.val * y f := by
  have hn : (support x).Nonempty := by
    obtain ⟨b,hb,i,a,rfl⟩ := hx
    exact ⟨b i,by simp [mem_support,replacementChart_basis p hb]⟩
  obtain ⟨e,he⟩ := hn
  have he' : y e ≠ 0 := show e ∈ support y from hs ▸ he
  refine ⟨Units.mk0 _ (div_ne_zero (show x e ≠ 0 from he) he'),?_⟩
  funext f
  have h := (div_eq_div_iff (show x e ≠ 0 from he) he').mp (cocircuit_ratio hp hx hy hs he f)
  change x f = x e / y e * y f
  rw [div_mul_eq_mul_div,eq_div_iff he',h,mul_comm]

/-- Equality of the families alone suffices. Their supports first recover
the dual matroid, then normalized vectors recover all replacement ratios. -/
theorem scalarEquivalent_iff_cocircuitVectors [Finite E] (hp : p.Weak) (hq : q.Weak) :
    p.ScalarEquivalent q ↔ p.cocircuitVectors = q.cocircuitVectors := by
  rw [scalarEquivalent_iff_ratios hp.1]
  constructor
  · rintro ⟨hs,hr⟩
    ext x
    constructor
    · rintro ⟨b,hb,i,a,rfl⟩
      exact ⟨b,(hs b).mp hb,i,a,funext fun f ↦ congrArg (a.val * ·) (hr b hb i f)⟩
    rintro ⟨b,hb,i,a,rfl⟩
    have hb' := (hs b).mpr hb
    exact ⟨b,hb',i,a,funext fun f ↦ congrArg (a.val * ·) (hr b hb' i f).symm⟩
  intro h
  have hn : p.native hp = q.native hq := by
    apply _root_.Matroid.dual_inj.mp
    apply _root_.Matroid.ext_isCircuit (by simp)
    intro K _
    change (p.native hp).IsCocircuit K ↔ (q.native hq).IsCocircuit K
    rw [← cocircuitVectors_support hp,← cocircuitVectors_support hq,h]
  have hs (b) : p b ≠ 0 ↔ q b ≠ 0 := by
    rw [← p.isBase_range,← q.isBase_range,← p.native_isBase hp,← q.native_isBase hq,hn]
  refine ⟨hs,?_⟩
  intro b hb i f
  have hb' := (hs b).mp hb
  have he := cocircuit_ratio hq (h ▸ replacement_mem hb i) (replacement_mem hb' i)
    (by rw [replacementChart_support hp hb,replacementChart_support hq hb',hn])
    (e := b i) (by simp [mem_support,replacementChart_basis p hb]) f
  change replacementChart p b f i = replacementChart q b f i
  simpa only [replacementChart_basis p hb,replacementChart_basis q hb',ite_true,div_one] using he

/-- After coefficient change allow all target units, including those
outside the image of the coefficient homomorphism. -/
theorem cocircuitVectors_map {G : Type*} [CommGroupWithZero G] [NullRelation G] [Tract G]
    (p : PluckerCoordinates F E r) (g : Hom F G) (z : E → G) :
    z ∈ (p.map g).cocircuitVectors ↔
      ∃ x ∈ p.cocircuitVectors, ∃ a : Gˣ, z = fun f ↦ a.val * g (x f) := by
  have hg (b : Fin r → E) (f) (i) :
      replacementChart (p.map g) b f i = g (replacementChart p b f i) :=
    (map_div₀ g.toMonoidWithZeroHom _ _).symm
  constructor
  · rintro ⟨b,hb,i,a,rfl⟩
    have hb' : p b ≠ 0 := by simpa using hb
    exact ⟨_,replacement_mem hb' i,a,funext fun f ↦ congrArg (a.val * ·) (hg b f i)⟩
  rintro ⟨_,⟨b,hb,i,a,rfl⟩,c,rfl⟩
  have ha : g a.val ≠ 0 := by simp
  refine ⟨b,by simpa using hb,i,c * Units.mk0 _ ha,?_⟩
  funext f
  simp [hg,mul_assoc]

end Applications.Matroid.PluckerCoordinates
