import Applications.Matroid.QuadrangleWeights

/-! # Integrating abelian basis values by label weights -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Quadrangles
open Set
variable {E G : Type*} [CommGroup G] {M : _root_.Matroid E} {B : Set E}
  {a b x y : E} {p q : Set E → G}

/-- Agreement on a basis and all of its neighbours. -/
def AgreeAt (M : _root_.Matroid E) (p q : Set E → G) (B : Set E) : Prop :=
  p B = q B ∧ ∀ ⦃a x⦄, Step M B a x → p (replace B a x) = q (replace B a x)

private theorem AgreeAt.corner (h : AgreeAt M p q B) (hp : Balanced M p) (hq : Balanced M q)
    (hB : M.IsBase B) (e : Step M B a x) (f : Step M B b y)
    (k : Step M (replace B a x) b y) :
    p (replace (replace B a x) b y) = q (replace (replace B a x) b y) := by
  apply mul_left_cancel (a := p B)
  rw [hp hB e f k,h.1,h.2 e,h.2 f,hq hB e f k]

/-- Two successive exchanges either stay near B or reach the opposite
corner of a quadrangle at B. Simultaneous exchange chooses the pairing. -/
theorem AgreeAt.move (h : AgreeAt M p q B) (hp : Balanced M p) (hq : Balanced M q)
    (hB : M.IsBase B) (e : Step M B a x) : AgreeAt M p q (replace B a x) := by
  refine ⟨h.2 e,?_⟩
  intro b y f
  have ha := e.inside
  have hx := e.outside
  have hb := f.inside
  have hy := f.outside
  have hd := f.base
  simp only [mem_replace] at hb hy
  by_cases hya : y = a
  · subst y
    by_cases hbx : b = x
    · rw [show replace (replace B a x) b a = B by ext; simp only [mem_replace]; grind]
      exact h.1
    rw [show replace (replace B a x) b a = replace B b x by ext; simp only [mem_replace]; grind]
      at hd ⊢
    exact h.2 ⟨by grind,hx,hd⟩
  have hyB : y ∉ B := by grind
  rcases hb with rfl | ⟨hb,hba⟩
  · rw [show replace (replace B a b) b y = replace B a y by ext; simp only [mem_replace]; grind]
      at hd ⊢
    exact h.2 ⟨ha,hyB,hd⟩
  obtain ⟨z,hz,h₁,h₂⟩ := KrasnerRecovery.simultaneous_exchange hB hd
    (e := y) ⟨by simp,hyB⟩
  simp only [mem_sdiff,mem_replace] at hz
  have hz' : z = b ∨ z = a := by grind
  rcases hz' with rfl | rfl
  · rw [show insert y B \ {z} = replace B z y by ext; simp; grind] at h₁
    exact h.corner hp hq hB e ⟨hb,hyB,h₁⟩ f
  rw [show insert y B \ {z} = replace B z y by ext; simp; grind] at h₁
  rw [show insert z (replace (replace B z x) b y) \ {y} = replace B b x by
    ext; simp; grind] at h₂
  rw [show replace (replace B z x) b y = replace (replace B b x) z y by
    ext; simp only [mem_replace]; grind] at hd ⊢
  exact h.corner hp hq hB ⟨hb,hx,h₂⟩ ⟨ha,hyB,h₁⟩
    ⟨by simp [ha,hba.symm],by simp only [mem_replace]; grind,hd⟩

theorem AgreeAt.all (h : AgreeAt M p q B) (hp : Balanced M p) (hq : Balanced M q)
    (hB : M.IsBase B) (hf : B.Finite) {D : Set E} (hD : M.IsBase D) : p D = q D := by
  have path := BasisPath.of_exchange (P := M.IsBase)
    (fun _ _ h₁ h₂ _ he ↦ h₁.exchange h₂ he) hB hD hf
  suffices AgreeAt M p q D from this.1
  clear hD
  induction path with
  | refl => exact h
  | step path _ _ ha hx hk ih => exact ih.move hp hq path.finish ⟨ha,hx,hk⟩

variable [Finite E]

/-- The global scalar cancels on each directed edge. -/
theorem Step.ratio (e : Step M B a x) (k : G) (t : E → G) :
    (k * labelProduct t (replace B a x)) / (k * labelProduct t B) = t x / t a := by
  have he := labelProduct_insert t (x := a) (B := B \ {a}) (by simp)
  rw [insert_sdiff_singleton,insert_eq_of_mem e.inside] at he
  rw [mul_div_mul_left_eq_div,he,replace,labelProduct_insert t (fun h ↦ e.outside h.1),
    mul_div_mul_right_eq_div]

theorem balanced_of_product (k : G) (t : E → G)
    (h : ∀ B, M.IsBase B → q B = k * labelProduct t B) : Balanced M q := by
  intro B a b x y hB e f g
  have he := (g.ratio k t).trans (f.ratio k t).symm
  rw [div_eq_div_iff_mul_eq_mul] at he
  rw [h _ hB,h _ g.base,h _ e.base,h _ f.base,mul_comm,he,mul_comm]

/-- Any abelian group is allowed, including groups with torsion. Only
values on bases are used, and the chosen basis may be arbitrary. -/
theorem integrate_at (hq : Balanced M q) (hB : M.IsBase B) :
    ∃ t : E → G, ∀ D, M.IsBase D →
      q D = q B / labelProduct t B * labelProduct t D := by
  obtain ⟨t,ht⟩ := hq.shortcuts.exists_potential ⟨B,hB⟩
  let k := q B / labelProduct t B
  let p := fun D ↦ k * labelProduct t D
  have h : AgreeAt M q p B := by
    have he : q B = p B := (div_mul_cancel _ _).symm
    refine ⟨he,?_⟩
    intro a x e
    have hw : t a * weight q B a x = t x := ht e.edge
    rw [e.forward,mul_comm] at hw
    have hw := div_eq_iff_eq_mul.mpr hw.symm
    have hr : p (replace B a x) / p B = t x / t a := e.ratio k t
    rw [← he,hw] at hr
    simpa using congrArg (· * q B) hr.symm
  exact ⟨t,fun _ hD ↦ h.all hq (balanced_of_product k t (fun _ _ ↦ rfl)) hB (toFinite _) hD⟩

theorem integrate : Balanced M q ↔
    ∃ (k : G) (t : E → G), ∀ B, M.IsBase B → q B = k * labelProduct t B := by
  constructor
  · intro hq
    obtain ⟨B,hB⟩ := M.exists_isBase
    obtain ⟨t,ht⟩ := integrate_at hq hB
    exact ⟨_,t,ht⟩
  · rintro ⟨k,t,h⟩
    exact balanced_of_product k t h

/-- Changing weights is absorbed by a single scalar precisely when
their ratios are constant on each exchange component. -/
theorem ambiguity {k : G} {t : E → G}
    (h : ∀ B, M.IsBase B → q B = k * labelProduct t B) (u : E → G) :
    (∃ l, ∀ B, M.IsBase B → q B = l * labelProduct u B) ↔
      ConstantOnExchanges M (fun e ↦ t e / u e) := by
  rw [← labelProduct_constant_iff]
  have hr (B : Set E) : labelProduct (fun e ↦ t e / u e) B =
      labelProduct t B / labelProduct u B := by simp [labelProduct,Finset.prod_div_distrib]
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨l / k,fun B hb ↦ ?_⟩
    rw [hr,div_eq_div_iff_mul_eq_mul,mul_comm,← h B hb,hl B hb]
  rintro ⟨c,hc⟩
  refine ⟨k * c,fun B hb ↦ ?_⟩
  rw [h B hb,mul_assoc,← hc B hb,hr,div_mul_cancel]

end Applications.Matroid.Quadrangles
