import Applications.Matroid.FundamentalPivot

/-! # From basis quadrangles to potentials on the fundamental graph -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Applications.Matroid.Quadrangles
open Graphs.WalkPotential
variable {E G : Type*} [CommGroup G] {M : _root_.Matroid E} {B : Set E}
  {a b x y : E} {q : Set E → G}

/-- Opposite products agree whenever the four corners are bases.
There is no condition on the two crossed exchanges. -/
def Balanced (M : _root_.Matroid E) (q : Set E → G) : Prop :=
  ∀ ⦃B a b x y⦄, M.IsBase B → Step M B a x → Step M B b y →
    Step M (replace B a x) b y →
    q B * q (replace (replace B a x) b y) = q (replace B a x) * q (replace B b y)

def weight (q : Set E → G) (B : Set E) (a x : E) : G := by
  classical
  exact if a ∈ B then q (replace B a x) / q B else q B / q (replace B x a)

theorem Step.forward (e : Step M B a x) (q : Set E → G) :
    weight q B a x = q (replace B a x) / q B := by simp [weight,e.inside]

theorem Step.backward (e : Step M B a x) (q : Set E → G) :
    weight q B x a = q B / q (replace B a x) := by simp [weight,e.outside]

private theorem from_inside (h : a ∈ B) (k : (graph M B).Adj a x) : Step M B a x :=
  Or.resolve_right k (fun f ↦ f.outside h)

private theorem from_outside (h : x ∉ B) (k : (graph M B).Adj x a) : Step M B a x :=
  Or.resolve_left k (fun f ↦ h f.inside)

/-- A square of edges at B gives a quadrangle based at B-a+x. -/
theorem Balanced.square (hq : Balanced M q)
    (e : Step M B a x) (f : Step M B b x) (g : Step M B a y) (k : Step M B b y)
    (hab : a ≠ b) (hxy : x ≠ y) :
    q (replace B a x) * q (replace B b y) = q (replace B a y) * q (replace B b x) := by
  have := e.inside
  have := e.outside
  have := f.inside
  have := g.outside
  have h₁ : replace (replace B a x) x y = replace B a y := by
    ext; simp only [mem_replace]; grind
  have h₂ : replace (replace B a x) b a = replace B b x := by
    ext; simp only [mem_replace]; grind
  have h₃ : replace (replace B a y) b a = replace B b y := by
    ext; simp only [mem_replace]; grind
  have h := hq e.base (a := x) (x := y) (b := b) (y := a)
    ⟨by simp,by simp only [mem_replace]; grind,h₁.symm ▸ g.base⟩
    ⟨by simp only [mem_replace]; grind,by simp only [mem_replace]; grind,h₂.symm ▸ f.base⟩
    (by rw [h₁]; exact ⟨by simp only [mem_replace]; grind,by simp only [mem_replace]; grind,
      h₃.symm ▸ k.base⟩)
  rwa [h₁,h₂,h₃] at h

theorem Balanced.laws (hq : Balanced M q) (B : Set E) : Local (graph M B) (weight q B) where
  reverse a x h := by
    rcases h with e | e <;> rw [e.forward,e.backward,div_mul_div_cancel,div_self']
  triangle a x b h k l := by
    rcases h with e | e
    · exact ((from_inside e.inside l).outside (from_outside e.outside k).inside).elim
    · exact ((from_inside e.inside k).outside (from_outside e.outside l).inside).elim
  square a x b y h k l n hab hxy _ _ := by
    rcases h with e | e
    · have f := from_outside e.outside k
      have g := from_inside e.inside l
      have j := from_outside g.outside n
      rw [e.forward,f.backward,g.forward,j.backward,div_mul_div_cancel,div_mul_div_cancel,
        div_eq_div_iff_mul_eq_mul,hq.square e f g j hab hxy]
    have f := from_inside e.inside k
    have g := from_outside e.outside l
    have j := from_inside g.inside n
    rw [e.backward,f.forward,g.backward,j.forward,mul_comm,mul_comm (q B / _),
      div_mul_div_cancel,div_mul_div_cancel,div_eq_div_iff_mul_eq_mul,
      hq.square j f g e hxy.symm hab.symm,mul_comm]

private theorem Balanced.keep (hq : Balanced M q) (hB : M.IsBase B) (m : Step M B a y)
    (k : (graph M B).Adj b x)
    (h : (¬ (graph M B).Adj a b ∧ ¬ (graph M B).Adj y b) ∨
      (¬ (graph M B).Adj a x ∧ ¬ (graph M B).Adj y x)) :
    (graph M (replace B a y)).Adj b x ∧ weight q B b x = weight q (replace B a y) b x := by
  rcases k with f | f
  · have g := m.survives f h
    refine ⟨g.edge,?_⟩
    rw [f.forward,g.forward,div_eq_div_iff_mul_eq_mul,mul_comm,mul_comm _ (q B),hq hB m f g]
  have g := m.survives f h.symm
  refine ⟨g.edge.symm,?_⟩
  rw [f.backward,g.backward,div_eq_div_iff_mul_eq_mul,hq hB m f g]

private theorem Balanced.pivot (hq : Balanced M q) (hB : M.IsBase B)
    (e : Step M B a x) (m : Step M B a y) (f : Step M B b y) (h : ¬ (graph M B).Adj x b) :
    (graph M (replace B a y)).Adj x b ∧
      weight q (replace B a y) x b = weight q B x a * (weight q B a y * weight q B y b) := by
  obtain ⟨k,hk⟩ := e.shortcut m f h
  refine ⟨k.edge.symm,?_⟩
  rw [k.backward,hk,e.backward,m.forward,f.backward,div_mul_div_cancel,div_mul_div_comm,
    ← hq hB e f (e.double f (.inr fun j ↦ h j.edge.symm)),mul_div_mul_left_eq_div]

theorem Balanced.shortcuts (hq : Balanced M q) :
    Shortcut (fun B : {S // M.IsBase S} ↦ graph M B.val) (fun B ↦ weight q B.val) where
  laws i := hq.laws i.val
  shorten i x a y b l k r _ h := by
    rcases k with m | m
    · obtain ⟨g,hg⟩ := hq.pivot i.property (from_inside m.inside l.symm) m
        (from_outside m.outside r) h
      exact ⟨⟨_,m.base⟩,g,hg,fun _ _ f hf ↦ hq.keep i.property m f hf⟩
    obtain ⟨g,hg⟩ := hq.pivot i.property (from_inside m.inside r) m
      (from_outside m.outside l.symm) (fun j ↦ h j.symm)
    refine ⟨⟨_,m.base⟩,g.symm,?_,fun _ _ f hf ↦ hq.keep i.property m f
      (hf.imp And.symm And.symm)⟩
    have rev {S : Set E} {u v : E} (p : (graph M S).Adj u v) :
        weight q S v u = (weight q S u v)⁻¹ :=
      eq_inv_of_mul_eq_one_left ((hq.laws S).reverse p.symm)
    rw [rev g,hg,mul_inv_rev,mul_inv_rev,← rev r.symm,← rev m.edge,← rev l.symm,mul_assoc]

end Applications.Matroid.Quadrangles
