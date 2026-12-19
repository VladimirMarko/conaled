import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Isomorphisms

/-! The two-term tangent complex of the circle acting on the complex plane. -/
noncomputable section
namespace Orbifolds.OrbitCore
open Complex

def anchor (z : ℂ) : ℝ →ₗ[ℝ] ℂ :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (I * z)

theorem apply_anchor (z : ℂ) (a : ℝ) : anchor z a = a * (I * z) := rfl

def target (g : Circle) (a : ℝ) (z v : ℂ) := (g : ℂ) * (v + anchor z a)

theorem differentiated (g : Circle) (a : ℝ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => (g : ℂ) * (Circle.exp (t*a) : ℂ) * (z + t * v))
      (target g a z v) 0 := by
  have e := ((((ofRealCLM.hasDerivAt (x := 0)).mul_const (a : ℂ)).mul_const I).cexp.const_mul
    (g : ℂ)).mul (((ofRealCLM.hasDerivAt (x := 0)).mul_const v).const_add z)
  simp only [ofRealCLM_apply,ofReal_one,ofReal_zero,zero_mul,exp_zero,mul_one,one_mul,add_zero] at e
  simp only [Circle.coe_exp,ofReal_mul]
  convert e using 1
  unfold target
  rw [apply_anchor]
  ring

theorem compose (g h : Circle) (a b : ℝ) (z v : ℂ) :
    target h b (g*z) (target g a z v) = target (h*g) (b+a) z v := by
  simp only [target,apply_anchor,Circle.coe_mul,ofReal_add]
  ring

abbrev Stabilizer (z : ℂ) := LinearMap.ker (anchor z)
abbrev Normal (z : ℂ) := ℂ ⧸ LinearMap.range (anchor z)

theorem fixed : anchor 0 = 0 := by ext; simp [apply_anchor]

theorem free {z : ℂ} (hz : z ≠ 0) : Stabilizer z = ⊥ := by
  ext a
  simp [Stabilizer,LinearMap.mem_ker,apply_anchor,hz,I_ne_zero]

def radial (z : ℂ) : ℂ →ₗ[ℝ] ℝ :=
  reLm.comp ((LinearMap.mul ℝ ℂ z⁻¹))

theorem radial_apply (z v : ℂ) : radial z v = (v / z).re := by
  change (z⁻¹ * v).re = _
  rw [div_eq_mul_inv,mul_comm]

theorem radial_kernel {z : ℂ} (hz : z ≠ 0) : LinearMap.range (anchor z) = LinearMap.ker (radial z) := by
  ext v
  rw [LinearMap.mem_ker,radial_apply,LinearMap.mem_range]
  constructor
  · rintro ⟨a,rfl⟩
    rw [apply_anchor,← mul_assoc,mul_div_cancel_right₀ _ hz]
    simp
  · intro h
    refine ⟨(v / z).im,?_⟩
    have k := re_add_im (v / z)
    rw [h,ofReal_zero,zero_add] at k
    rw [apply_anchor,← mul_assoc,k,div_mul_cancel₀ _ hz]

def freeNormal {z : ℂ} (hz : z ≠ 0) : Normal z ≃ₗ[ℝ] ℝ :=
  (Submodule.quotEquivOfEq _ _ (radial_kernel hz)).trans
    ((radial z).quotKerEquivOfSurjective fun r => ⟨r * z, by
      rw [radial_apply,mul_div_cancel_right₀ _ hz,ofReal_re]⟩)

def fixedNormal : Normal 0 ≃ₗ[ℝ] ℂ :=
  (LinearMap.range (anchor 0)).quotEquivOfEqBot (by rw [fixed,LinearMap.range_zero])

def rotation (g : Circle) : ℂ ≃ₗ[ℝ] ℂ where
  toFun v := g * v
  invFun v := (g : ℂ)⁻¹ * v
  left_inv _ := inv_mul_cancel_left₀ (Circle.coe_ne_zero g) _
  right_inv _ := mul_inv_cancel_left₀ (Circle.coe_ne_zero g) _
  map_add' _ _ := mul_add _ _ _
  map_smul' _ _ := mul_smul_comm _ _ _

theorem chain (g : Circle) (z : ℂ) (a : ℝ) :
    rotation g (anchor z a) = anchor (g*z) a := by
  change (g : ℂ) * _ = _
  rw [apply_anchor,apply_anchor]
  ring

theorem orbit_range (g : Circle) (z : ℂ) :
    (LinearMap.range (anchor z)).map (rotation g).toLinearMap =
      LinearMap.range (anchor (g*z)) := by
  rw [← LinearMap.range_comp]
  exact congrArg LinearMap.range (LinearMap.ext (chain g z))

def transport (g : Circle) (z : ℂ) : Normal z ≃ₗ[ℝ] Normal (g*z) :=
  Submodule.Quotient.equiv _ _ (rotation g) (orbit_range g z)

abbrev cls (z v : ℂ) : Normal z := Submodule.Quotient.mk v

theorem transport_cls (g : Circle) (z v : ℂ) :
    transport g z (cls z v) = cls (g*z) (g*v) := rfl

theorem forget_speed (g : Circle) (a : ℝ) (z v : ℂ) :
    cls (g*z) (target g a z v) = transport g z (cls z v) := by
  rw [transport_cls]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨a,?_⟩
  change anchor _ _ = target _ _ _ _ - _
  rw [← chain,target,mul_add]
  change (g : ℂ) * anchor z a = _
  abel

theorem cast_cls {z w : ℂ} (e : z = w) (v : ℂ) :
    e ▸ cls z v = cls w v := by subst w; rfl

theorem follow (g h : Circle) (z : ℂ) (v : Normal z) :
    transport h (g*z) (transport g z v) =
      (show ((h*g : Circle) : ℂ)*z = (h : ℂ)*(g*z) by rw [Circle.coe_mul,mul_assoc]) ▸
        transport (h*g) z v := by
  induction v using Submodule.Quotient.induction_on with
  | H v =>
    change cls _ (h * (g * v)) = _
    erw [transport_cls,cast_cls,Circle.coe_mul,mul_assoc]

end Orbifolds.OrbitCore

namespace Orbifolds.OrbitAtlas

variable {G X : Type} [Group G] [TopologicalSpace X]

structure Atlas (X : Type) [TopologicalSpace X] where
  Index : Type
  patch : Index → Set X
  isOpen : ∀ i, IsOpen (patch i)
  cover : ∀ x, ∃ i, x ∈ patch i

structure Action (G X : Type) [Group G] where
  act : G → X → X
  unit : ∀ x, act 1 x = x
  mul : ∀ g h x, act (g*h) x = act g (act h x)

structure Point (A : Atlas X) where
  chart : A.Index
  val : X
  mem : val ∈ A.patch chart

variable {A B C D : Atlas X} {a : Action G X}
    {x : Point A} {y : Point B} {z : Point C} {w : Point D}

/-- Mixed arrows between two presentations of the same action. -/
@[ext] structure Bridge (a : Action G X) (x : Point A) (y : Point B) where
  label : G
  receipt : a.act label x.val = y.val

namespace Bridge

def id (a : Action G X) (x : Point A) : Bridge a x x := ⟨1,a.unit _⟩

def thenTo (f : Bridge a x y) (g : Bridge a y z) : Bridge a x z :=
  ⟨g.label * f.label, by rw [a.mul,f.receipt,g.receipt]⟩

def reverse (f : Bridge a x y) : Bridge a y x :=
  ⟨f.label⁻¹,by rw [← f.receipt,← a.mul,inv_mul_cancel,a.unit]⟩

theorem assoc (f : Bridge a x y) (g : Bridge a y z) (h : Bridge a z w) :
    (f.thenTo g).thenTo h = f.thenTo (g.thenTo h) := Bridge.ext (mul_assoc _ _ _).symm

@[simp] theorem left (f : Bridge a x y) : (id a x).thenTo f = f := Bridge.ext (mul_one _)
@[simp] theorem right (f : Bridge a x y) : f.thenTo (id a y) = f := Bridge.ext (one_mul _)
@[simp] theorem cancel (f : Bridge a x y) : f.thenTo f.reverse = id a x := Bridge.ext (inv_mul_cancel _)
@[simp] theorem cancel' (f : Bridge a x y) : f.reverse.thenTo f = id a y := Bridge.ext (mul_inv_cancel _)

theorem principal (f : Bridge a x y) (g : Bridge a x z) :
    ∃! h : Bridge a y z, f.thenTo h = g := by
  refine ⟨f.reverse.thenTo g,by dsimp only; rw [← assoc,cancel,left],?_⟩
  intro h e
  rw [← e,← assoc,cancel',left]

theorem principal' (f : Bridge a y z) (g : Bridge a x z) :
    ∃! h : Bridge a x y, h.thenTo f = g := by
  refine ⟨g.thenTo f.reverse,by dsimp only; rw [assoc,cancel',right],?_⟩
  intro h e
  rw [← e,assoc,cancel,right]
end Bridge

structure Factor (a : Action G X) (B : Atlas X) (x : Point A) (z : Point C) where
  mid : Point B
  first : Bridge a x mid
  last : Bridge a mid z

namespace Factor
def join (p : Factor a B x z) := p.first.thenTo p.last

def atPatch (f : Bridge a x z) (i : B.Index) (h : x.val ∈ B.patch i) : Factor a B x z :=
  ⟨⟨i,x.val,h⟩,⟨1,a.unit _⟩,⟨f.label,f.receipt⟩⟩

theorem join_patch (f : Bridge a x z) (i : B.Index) (h : x.val ∈ B.patch i) :
    (atPatch f i h).join = f := Bridge.ext (mul_one _)

theorem balanced (p q : Factor a B x z) : p.join = q.join ↔
    ∃! u : Bridge a p.mid q.mid, p.first.thenTo u = q.first ∧ u.thenTo q.last = p.last := by
  constructor
  · intro e
    obtain ⟨u,h,k⟩ := Bridge.principal p.first q.first
    refine ⟨u,⟨h,?_⟩,fun v hv => k v hv.1⟩
    exact (Bridge.principal p.first p.join).unique
      (by rw [← Bridge.assoc,h];exact e.symm) rfl
  · rintro ⟨u,⟨h,k⟩,_⟩
    unfold join
    rw [← k,← Bridge.assoc,h]


def split (B : Atlas X) (f : Bridge a x z) : Factor a B x z :=
  atPatch f (B.cover x.val).choose (B.cover x.val).choose_spec

@[simp] theorem join_split (B : Atlas X) (f : Bridge a x z) :
    (split B f).join = f := join_patch _ _ _

theorem descent {R : Type*} (u : Factor a B x z → R)
    (h : ∀ p q, ∀ v : Bridge a p.mid q.mid,
      p.first.thenTo v = q.first → v.thenTo q.last = p.last → u p = u q) :
    ∃! l : Bridge a x z → R, ∀ p, l p.join = u p := by
  refine ⟨fun f => u (split B f),?_,?_⟩
  · intro p
    obtain ⟨v,⟨l,r⟩,_⟩ := (balanced (split B p.join) p).mp (join_split _ _)
    exact h _ _ v l r
  · intro l e
    funext f
    simpa using e (split B f)
end Factor

open scoped ContDiff Topology
open Filter

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- In source coordinates, multiply two labels in an open middle patch.
A chart of the balanced quotient has coordinates (total label, source).
Only germs inside the source and target patches matter. -/
theorem smooth_quotient (a : Action G X) (B : Atlas X)
    (source target : Set X) (t : E)
    (label : (E → G) → Prop) (point : (E → X) → Prop)
    (unit : label (fun _ => 1))
    (mul : ∀ g h, label g → label h → label (fun s => g s * h s))
    (cont : ∀ x, point x → ContinuousAt x t)
    (out : G → X → F) (two : B.Index → G → G → X → F)
    (factor : ∀ i g h x, x ∈ source → a.act (g*h) x ∈ target → a.act h x ∈ B.patch i →
      two i g h x = out (g*h) x) :
    (∀ k x, label k → point x →
      (∀ᶠ s in 𝓝 t, x s ∈ source ∧ a.act (k s) (x s) ∈ target) →
      ContDiffAt ℝ ∞ (fun s => out (k s) (x s)) t) ↔
    (∀ i g h x, label g → label h → point x →
      (∀ᶠ s in 𝓝 t, x s ∈ source ∧ a.act (g s * h s) (x s) ∈ target ∧
        a.act (h s) (x s) ∈ B.patch i) →
      ContDiffAt ℝ ∞ (fun s => two i (g s) (h s) (x s)) t) := by
  constructor
  · intro e i g h x hg hh hx valid
    apply (e _ x (mul g h hg hh) hx (valid.mono fun _ v => ⟨v.1,v.2.1⟩)).congr_of_eventuallyEq
    filter_upwards [valid] with s hs
    exact factor _ _ _ _ hs.1 hs.2.1 hs.2.2
  · intro e k x hk hx valid
    obtain ⟨i,hi⟩ := B.cover (x t)
    have patch := (cont x hx).preimage_mem_nhds ((B.isOpen i).mem_nhds hi)
    apply (e i k (fun _ => 1) x hk unit hx ?_).congr_of_eventuallyEq
    · filter_upwards [valid,patch] with s hs hm
      simpa using (factor i (k s) 1 (x s) hs.1 (by simpa using hs.2)
        (by rw [a.unit];exact hm)).symm
    · filter_upwards [valid,patch] with s hs hm
      rw [mul_one,a.unit]
      exact ⟨hs.1,hs.2,hm⟩
end Orbifolds.OrbitAtlas

namespace Orbifolds.OrbitCore
open OrbitAtlas
def original : Action Circle ℂ where
  act g z := g * z
  unit z := by simp
  mul g h x := by simp [mul_assoc]

abbrev Speed := Circle × Multiplicative ℝ
abbrev Plane := ℂ × ℂ

def tangent : Action Speed Plane where
  act g x := (g.1 * x.1,target g.1 g.2.toAdd x.1 x.2)
  unit x := by ext <;> simp [target]
  mul g h x := by
    apply Prod.ext
    · change ((↑(g.1*h.1) : ℂ) * x.1) = _
      rw [Circle.coe_mul,mul_assoc]
    · exact (compose h.1 g.1 h.2.toAdd g.2.toAdd x.1 x.2).symm

def lifted (A : Atlas ℂ) : Atlas Plane where
  Index := A.Index
  patch i := Prod.fst ⁻¹' A.patch i
  isOpen i := (A.isOpen i).preimage continuous_fst
  cover x := A.cover x.1

variable {A B C : Atlas ℂ} {x : Point (lifted A)} {y : Point (lifted B)}
    {z : Point (lifted C)}
def foot (x : Point (lifted A)) : Point A := ⟨x.chart,x.val.1,x.mem⟩

def project (f : Bridge tangent x y) : Bridge original (foot x) (foot y) :=
  ⟨f.label.1,congrArg Prod.fst f.receipt⟩

theorem project_join (f : Bridge tangent x y) (g : Bridge tangent y z) :
    project (f.thenTo g) = (project f).thenTo (project g) := Bridge.ext rfl

theorem tangent_join (f : Bridge tangent x y) (g : Bridge tangent y z) :
    (f.thenTo g).label.2.toAdd = g.label.2.toAdd + f.label.2.toAdd := rfl

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def SmoothSpeed (t : E) (k : E → Speed) : Prop :=
  ContDiffAt ℝ ∞ (fun s => ((k s).1 : ℂ)) t ∧
  ContDiffAt ℝ ∞ (fun s => (k s).2.toAdd) t

theorem speed_mul (t : E) (g h : E → Speed) (u : SmoothSpeed t g) (v : SmoothSpeed t h) :
    SmoothSpeed t (fun s => g s * h s) := ⟨u.1.mul v.1,u.2.add v.2⟩

theorem speed_inv (t : E) (g : E → Speed) (u : SmoothSpeed t g) :
    SmoothSpeed t (fun s => (g s)⁻¹) :=
  ⟨u.1.inv (Circle.coe_ne_zero _),u.2.neg⟩


theorem speed_act (t : E) (g : E → Speed) (x : E → Plane)
    (u : SmoothSpeed t g) (v : ContDiffAt ℝ ∞ x t) :
    ContDiffAt ℝ ∞ (fun s => tangent.act (g s) (x s)) t := by
  refine (u.1.mul v.fst).prodMk (u.1.mul (v.snd.add ?_))
  exact u.2.smul (contDiffAt_const.mul v.fst)

theorem differentiated_product (g h : Circle) (a b : ℝ) :
    HasDerivAt (fun t : ℝ =>
      ((h : ℂ) * (Circle.exp (t*b) : ℂ)) * ((g : ℂ) * (Circle.exp (t*a) : ℂ)))
      ((↑(h*g) : ℂ) * ((b+a : ℝ) * Complex.I)) 0 := by
  have e (k : Circle) (c : ℝ) :=
    ((((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const (c : ℂ)).mul_const Complex.I).cexp.const_mul
      (k : ℂ))
  have d := (e h b).mul (e g a)
  simp only [Complex.ofRealCLM_apply,Complex.ofReal_one,Complex.ofReal_zero,zero_mul,
    Complex.exp_zero,mul_one,one_mul] at d
  simp only [Circle.coe_exp,Complex.ofReal_mul]
  convert d using 1
  rw [Circle.coe_mul,Complex.ofReal_add]
  ring

end Orbifolds.OrbitCore

namespace Orbifolds.OrbitCore
open Complex

/-- All velocities of actual curves on the circle have a unique angular speed. -/
theorem angular (f : ℝ → Circle) (v : ℂ) (h : HasDerivAt (fun t => (f t : ℂ)) v 0) :
    ∃! a : ℝ, anchor (f 0) a = v := by
  have c : (fun t => (f t : ℂ) * star (f t : ℂ)) = fun _ => (1 : ℂ) := by
    funext t
    change (f t : ℂ) * (starRingEnd ℂ) (f t) = 1
    rw [mul_conj,normSq_eq_norm_sq,Circle.norm_coe]
    simp
  have d := h.mul h.star
  change HasDerivAt (fun t => (f t : ℂ) * star (f t : ℂ)) _ _ at d
  rw [c] at d
  have r := congrArg Complex.re (d.unique (hasDerivAt_const (0 : ℝ) (1 : ℂ)))
  have n : v ∈ LinearMap.range (anchor (f 0)) := by
    rw [radial_kernel (Circle.coe_ne_zero _),LinearMap.mem_ker,radial_apply,div_re,
      normSq_eq_norm_sq,Circle.norm_coe,one_pow,div_one,div_one]
    simp [Complex.mul_re] at r
    linarith
  obtain ⟨a,ha⟩ := n
  exact ⟨a,ha,fun b hb => LinearMap.ker_eq_bot.mp (free (Circle.coe_ne_zero _)) (hb.trans ha.symm)⟩
end Orbifolds.OrbitCore

namespace Orbifolds.OrbitAtlas
variable {G X : Type} [Group G] [TopologicalSpace X]

def domain (a : Action G X) (A B : Atlas X) (i : A.Index) (j : B.Index) : Set (G × X) :=
  {p | p.2 ∈ A.patch i ∧ a.act p.1 p.2 ∈ B.patch j}

def coordinates (a : Action G X) (A B : Atlas X) :
    (Σ x : Point A, Σ y : Point B, Bridge a x y) ≃
      Σ i : A.Index, Σ j : B.Index, ↥(domain a A B i j) where
  toFun
    | ⟨x,y,f⟩ => ⟨x.chart,y.chart,(f.label,x.val),x.mem,f.receipt.symm ▸ y.mem⟩
  invFun
    | ⟨i,j,⟨(g,x),hx,hy⟩⟩ => ⟨⟨i,x,hx⟩,⟨j,a.act g x,hy⟩,g,rfl⟩
  left_inv := by
    rintro ⟨⟨i,x,hx⟩,⟨j,y,hy⟩,g,e⟩
    change a.act g x = y at e
    subst y
    rfl
  right_inv := by rintro ⟨i,j,⟨⟨g,x⟩,hx,hy⟩⟩; rfl

theorem domain_open [TopologicalSpace G] (a : Action G X)
    (h : Continuous (fun p : G × X => a.act p.1 p.2))
    (A B : Atlas X) (i : A.Index) (j : B.Index) : IsOpen (domain a A B i j) :=
  ((A.isOpen i).preimage continuous_snd).inter ((B.isOpen j).preimage h)

open Orbifolds.OrbitCore
theorem ordinary_open (A B : Atlas ℂ) (i : A.Index) (j : B.Index) :
    IsOpen (domain original A B i j) := by
  apply domain_open
  unfold original
  dsimp
  fun_prop

theorem lifted_open (A B : Atlas ℂ) (i : A.Index) (j : B.Index) :
    IsOpen (domain tangent (lifted A) (lifted B) i j) :=
  (ordinary_open A B i j).preimage (show Continuous
    (fun p : Speed × Plane => (p.1.1,p.2.1)) by fun_prop)
end Orbifolds.OrbitAtlas

namespace Orbifolds.OrbitCore
theorem stabilizer_fixed : Stabilizer 0 = ⊤ := by
  unfold Stabilizer
  rw [fixed,LinearMap.ker_zero]
end Orbifolds.OrbitCore


namespace Orbifolds.OrbitAtlas
open Filter Topology
variable {G X : Type} [Group G] [TopologicalSpace X]
    (a : Action G X) (A B C : Atlas X) (i : A.Index) (j : C.Index)

/-- A composable pair in source coordinates. The first label applied is h. -/
def pairs (l : B.Index) : Set (G × G × X) :=
  {p | (p.1*p.2.1,p.2.2) ∈ domain a A C i j ∧ a.act p.2.1 p.2.2 ∈ B.patch l}

def productChart (l : B.Index) (p : ↥(pairs a A B C i j l)) : ↥(domain a A C i j) :=
  ⟨(p.val.1*p.val.2.1,p.val.2.2),p.property.1⟩

variable [TopologicalSpace G] [ContinuousMul G]

theorem pairs_open (l : B.Index) (h : Continuous (fun p : G × X => a.act p.1 p.2)) :
    IsOpen (pairs a A B C i j l) :=
  ((domain_open a h A C i j).preimage (show Continuous
    (fun p : G × G × X => (p.1*p.2.1,p.2.2)) by fun_prop)).inter
    ((B.isOpen l).preimage (h.comp continuous_snd))

theorem final_topology (s : Set ↥(domain a A C i j)) :
    IsOpen s ↔ ∀ l, IsOpen (productChart a A B C i j l ⁻¹' s) := by
  constructor
  · intro h l
    exact h.preimage (show Continuous (productChart a A B C i j l) by
      unfold productChart
      fun_prop)
  intro h
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨l,hl⟩ := B.cover p.val.2
  let lift := fun q : ↥(domain a A C i j) => (q.val.1,(1 : G),q.val.2)
  have good (q : ↥(domain a A C i j)) (e : q.val.2 ∈ B.patch l) :
      lift q ∈ pairs a A B C i j l := by
    simp only [lift,pairs,Set.mem_ofPred_eq,mul_one,a.unit]
    exact ⟨q.property,e⟩
  obtain ⟨u,hu,eq⟩ := isOpen_induced_iff.mp (h l)
  have start : lift p ∈ u := by
    change (⟨lift p,good p hl⟩ : ↥(pairs a A B C i j l)) ∈ Subtype.val ⁻¹' u
    rw [eq,Set.mem_preimage]
    convert hp using 2
    exact Subtype.ext (Prod.ext (mul_one _) rfl)
  have c : Continuous lift := by unfold lift; fun_prop
  filter_upwards [c.continuousAt (hu.mem_nhds start),
    (continuous_snd.comp continuous_subtype_val).continuousAt ((B.isOpen l).mem_nhds hl)]
    with q hq hmem
  change (⟨lift q,good q hmem⟩ : ↥(pairs a A B C i j l)) ∈ Subtype.val ⁻¹' u at hq
  rw [eq,Set.mem_preimage] at hq
  convert hq using 2
  exact Subtype.ext (Prod.ext (mul_one _).symm rfl)
end Orbifolds.OrbitAtlas

namespace Orbifolds.OrbitCore
open Complex OrbitAtlas

theorem tangent_continuous : Continuous (fun p : Speed × Plane => tangent.act p.1 p.2) := by
  change Continuous (fun p : Speed × Plane =>
    ((p.1.1 : ℂ) * p.2.1,(p.1.1 : ℂ) * (p.2.2 + (p.1.2.toAdd : ℂ) * (I * p.2.1))))
  fun_prop

theorem proper_source_target (K : Set (ℂ × ℂ)) (h : IsCompact K) :
    IsCompact ((fun p : Circle × ℂ => (p.2,original.act p.1 p.2)) ⁻¹' K) := by
  have c : Continuous (fun p : Circle × ℂ => (p.2,original.act p.1 p.2)) := by
    change Continuous (fun p : Circle × ℂ => (p.2,(p.1 : ℂ) * p.2))
    fun_prop
  apply (isCompact_univ.prod (h.image continuous_fst)).of_isClosed_subset
    (h.isClosed.preimage c)
  exact fun p hp => ⟨Set.mem_univ _,_,hp,rfl⟩

theorem tangent_noncompact : ¬ IsCompact
    {p : Speed × Plane | p.2 = 0 ∧ tangent.act p.1 p.2 = 0} := by
  intro h
  have c : Continuous (fun p : Speed × Plane => p.1.2.toAdd) := by fun_prop
  have e := h.image c
  obtain ⟨b,hb⟩ := e.bddAbove
  exact (lt_add_one b).not_ge (hb (show b+1 ∈ _ from
    ⟨((1,Multiplicative.ofAdd (b+1)),0),⟨rfl,by simp [tangent,target,apply_anchor]⟩,rfl⟩))
end Orbifolds.OrbitCore

namespace Orbifolds.OrbitAtlas
variable {G X : Type} [Group G] [TopologicalSpace X]
    (a : Action G X) (A B C : Atlas X)

abbrev Chain := Σ x : Point A, Σ z : Point C, Factor a B x z

def pairCoordinates : Chain a A B C ≃
    Σ i : A.Index, Σ j : C.Index, Σ l : B.Index, ↥(pairs a A B C i j l) where
  toFun
    | ⟨x,z,y,h,g⟩ => ⟨x.chart,z.chart,y.chart,(g.label,h.label,x.val),
        ⟨x.mem,by rw [a.mul,h.receipt,g.receipt]; exact z.mem⟩,
        h.receipt.symm ▸ y.mem⟩
  invFun
    | ⟨i,j,l,⟨(g,h,x),⟨hx,hz⟩,hy⟩⟩ =>
      ⟨⟨i,x,hx⟩,⟨j,a.act (g*h) x,hz⟩,⟨l,a.act h x,hy⟩,⟨h,rfl⟩,g,(a.mul g h x).symm⟩
  left_inv := by
    rintro ⟨⟨i,x,hx⟩,⟨j,z,hz⟩,⟨l,y,hy⟩,⟨h,e⟩,g,f⟩
    change a.act h x = y at e
    subst y
    change a.act g (a.act h x) = z at f
    rw [← a.mul] at f
    subst f
    rfl
  right_inv := by rintro ⟨i,j,l,⟨⟨g,h,x⟩,hx,hy⟩⟩; rfl

theorem chart_join (p : Chain a A B C) :
    coordinates a A C ⟨p.1,p.2.1,p.2.2.join⟩ =
      let q := pairCoordinates a A B C p
      ⟨q.1,q.2.1,productChart a A B C q.1 q.2.1 q.2.2.1 q.2.2.2⟩ := rfl

open scoped ContDiff Topology
open Filter
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A balanced smooth family on actual factors has a unique descent.
The chart extension outside the domain is arbitrary and never tested. -/
theorem smooth_descent (i : A.Index) (j : C.Index) (t : E)
    (label : (E → G) → Prop) (point : (E → X) → Prop)
    (unit : label (fun _ => 1))
    (mul : ∀ g h, label g → label h → label (fun s => g s * h s))
    (cont : ∀ x, point x → ContinuousAt x t)
    (u : Chain a A B C → F)
    (bal : ∀ x z (p q : Factor a B x z), ∀ v : Bridge a p.mid q.mid,
      p.first.thenTo v = q.first → v.thenTo q.last = p.last →
      u ⟨x,z,p⟩ = u ⟨x,z,q⟩)
    (two : B.Index → G → G → X → F)
    (rep : ∀ l g h x (w : (g,h,x) ∈ pairs a A B C i j l),
      two l g h x = u ((pairCoordinates a A B C).symm ⟨i,j,l,⟨_,w⟩⟩))
    (sm : ∀ l g h x, label g → label h → point x →
      (∀ᶠ s in 𝓝 t, x s ∈ A.patch i ∧ a.act (g s * h s) (x s) ∈ C.patch j ∧
        a.act (h s) (x s) ∈ B.patch l) →
      ContDiffAt ℝ ∞ (fun s => two l (g s) (h s) (x s)) t) :
    ∃! f : (Σ x : Point A, Σ z : Point C, Bridge a x z) → F,
      (∀ p : Chain a A B C, f ⟨p.1,p.2.1,p.2.2.join⟩ = u p) ∧
      ∃ out : G → X → F, (∀ k x (w : (k,x) ∈ domain a A C i j),
        out k x = f ((coordinates a A C).symm ⟨i,j,⟨_,w⟩⟩)) ∧
      ∀ k x, label k → point x →
        (∀ᶠ s in 𝓝 t, x s ∈ A.patch i ∧ a.act (k s) (x s) ∈ C.patch j) →
        ContDiffAt ℝ ∞ (fun s => out (k s) (x s)) t := by
  classical
  have d (x : Point A) (z : Point C) :=
    Factor.descent (fun p : Factor a B x z => u ⟨x,z,p⟩) (bal x z)
  let f := fun p : (Σ x : Point A, Σ z : Point C, Bridge a x z) =>
    (d p.1 p.2.1).exists.choose p.2.2
  have eq (p : Chain a A B C) : f ⟨p.1,p.2.1,p.2.2.join⟩ = u p :=
    (d p.1 p.2.1).exists.choose_spec p.2.2
  let out := fun k x => if w : (k,x) ∈ domain a A C i j then
    f ((coordinates a A C).symm ⟨i,j,⟨_,w⟩⟩) else 0
  refine ⟨f,⟨eq,out,fun k x w => dite_eq_left w,?_⟩,?_⟩
  · refine (smooth_quotient a B _ _ t label point unit mul cont out two ?_).mpr sm
    intro l g h x hx hz hy
    have w : (g,h,x) ∈ pairs a A B C i j l := ⟨⟨hx,hz⟩,hy⟩
    rw [rep l g h x w,show out (g*h) x = _ from dite_eq_left w.1]
    exact (eq ((pairCoordinates a A B C).symm ⟨i,j,l,⟨_,w⟩⟩)).symm
  · intro g hg
    funext p
    exact congrFun ((d p.1 p.2.1).unique (y₁ := fun h => g ⟨p.1,p.2.1,h⟩)
      (fun q => hg.1 ⟨p.1,p.2.1,q⟩) (d p.1 p.2.1).exists.choose_spec) p.2.2
end Orbifolds.OrbitAtlas

namespace Orbifolds.OrbitCore
open Complex OrbitAtlas Filter Topology

def turn (g : Circle) (a : ℝ) (t : ℝ) := g * Circle.exp (t*a)

theorem turn_deriv (g : Circle) (a : ℝ) :
    HasDerivAt (fun t => (turn g a t : ℂ)) (anchor g a) 0 := by
  have d := differentiated_product g 1 a 0
  simpa [turn,apply_anchor,mul_comm,mul_left_comm,mul_assoc] using d

/-- Ordinary curves of matching pairs, recorded in angular coordinates.
The middle point follows the first arrow. Its velocity is forced. -/
theorem pair_velocity (A B C : Atlas ℂ) (i : A.Index) (j : C.Index) (l : B.Index)
    (g h : Circle) (a b : ℝ) (z v : ℂ) :
    ((g,Multiplicative.ofAdd a),(h,Multiplicative.ofAdd b),z,v) ∈
      pairs tangent (lifted A) (lifted B) (lifted C) i j l ↔
    ∃ (p q : ℝ → Circle) (x : ℝ → ℂ),
      (∀ᶠ t in 𝓝 0, (p t,q t,x t) ∈ pairs original A B C i j l) ∧
      p 0 = g ∧ q 0 = h ∧ x 0 = z ∧
      HasDerivAt (fun t => (p t : ℂ)) (anchor g a) 0 ∧
      HasDerivAt (fun t => (q t : ℂ)) (anchor h b) 0 ∧ HasDerivAt x v 0 := by
  change (g,h,z) ∈ pairs original A B C i j l ↔ _
  constructor
  · intro mem
    have e (k : Circle) (r : ℝ) : turn k r 0 = k := by simp [turn]
    have c : Continuous (fun t : ℝ => (turn g a t,turn h b t,z + t*v)) := by
      unfold turn
      fun_prop
    have o := pairs_open original A B C i j l (by unfold original; dsimp; fun_prop)
    refine ⟨turn g a,turn h b,fun t => z + t*v,
      c.continuousAt.preimage_mem_nhds (o.mem_nhds ?_),e _ _,e _ _,by simp,
      turn_deriv _ _,turn_deriv _ _,?_⟩
    · simpa [e] using mem
    · simpa using ((ofRealCLM.hasDerivAt (x := 0)).mul_const v).const_add z
  · rintro ⟨p,q,x,u,rfl,rfl,rfl,_⟩
    exact u.self_of_nhds

theorem pair_derivatives (p q : ℝ → Circle) (x : ℝ → ℂ) (a b : ℝ) (v : ℂ)
    (dp : HasDerivAt (fun t => (p t : ℂ)) (anchor (p 0) a) 0)
    (dq : HasDerivAt (fun t => (q t : ℂ)) (anchor (q 0) b) 0)
    (dx : HasDerivAt x v 0) :
    HasDerivAt (fun t => (q t : ℂ) * x t) (target (q 0) b (x 0) v) 0 ∧
    HasDerivAt (fun t => ((p t * q t : Circle) : ℂ)) (anchor (↑(p 0 * q 0) : ℂ) (a+b)) 0 := by
  constructor
  · convert dq.mul dx using 1
    simp only [target,apply_anchor]
    ring
  · simp only [Circle.coe_mul]
    convert dp.mul dq using 1
    simp only [apply_anchor,ofReal_add]
    ring
end Orbifolds.OrbitCore
noncomputable section
namespace Orbifolds.OrbitAtlas
open Filter Topology

variable {G X : Type} [Group G] [TopologicalSpace X]
    {a : Action G X} {A B C : Atlas X}

abbrev Total (a : Action G X) (A C : Atlas X) := Σ x : Point A, Σ z : Point C, Bridge a x z

def collapse (p : Chain a A B C) : Total a A C := ⟨p.1,p.2.1,p.2.2.join⟩

variable {E : Type} [TopologicalSpace E]

def ArrowPlot (t : E) (L : (E → G) → Prop) (P : (E → X) → Prop)
    (v : E → Total a A C) : Prop :=
  L (fun s => (v s).2.2.label) ∧ P (fun s => (v s).1.val) ∧
    ∀ᶠ s in 𝓝 t, (v s).1.chart = (v t).1.chart ∧ (v s).2.1.chart = (v t).2.1.chart

def PairPlot (t : E) (L : (E → G) → Prop) (P : (E → X) → Prop)
    (v : E → Chain a A B C) : Prop :=
  L (fun s => (v s).2.2.last.label) ∧ L (fun s => (v s).2.2.first.label) ∧
    P (fun s => (v s).1.val) ∧ ∀ᶠ s in 𝓝 t, (v s).1.chart = (v t).1.chart ∧
      (v s).2.1.chart = (v t).2.1.chart ∧ (v s).2.2.mid.chart = (v t).2.2.mid.chart

theorem multiply_plot (t : E) (L : (E → G) → Prop) (P : (E → X) → Prop)
    (mul : ∀ g h, L g → L h → L (fun s => g s * h s))
    (v : E → Chain a A B C) (hv : PairPlot t L P v) :
    ArrowPlot t L P (collapse ∘ v) :=
  ⟨mul _ _ hv.1 hv.2.1,hv.2.2.1,hv.2.2.2.mono fun _ h => ⟨h.1,h.2.1⟩⟩

theorem lift_plot (B : Atlas X) (t : E) (L : (E → G) → Prop) (P : (E → X) → Prop)
    (unit : L (fun _ => 1)) (cont : ∀ x, P x → ContinuousAt x t)
    (v : E → Total a A C) (hv : ArrowPlot t L P v) :
    ∃ w : E → Chain a A B C, PairPlot t L P w ∧ collapse ∘ w = v := by
  classical
  obtain ⟨i,hi⟩ := B.cover (v t).1.val
  let j := fun s => if (v s).1.val ∈ B.patch i then i else (B.cover (v s).1.val).choose
  have hj (s) : (v s).1.val ∈ B.patch (j s) := by
    unfold j
    split
    · assumption
    · exact (B.cover _).choose_spec
  refine ⟨fun s => ⟨(v s).1,(v s).2.1,Factor.atPatch (v s).2.2 (j s) (hj s)⟩,
    ⟨hv.1,unit,hv.2.1,?_⟩,?_⟩
  · filter_upwards [hv.2.2,(cont _ hv.2.1).preimage_mem_nhds ((B.isOpen i).mem_nhds hi)]
      with s h hs
    change (v s).1.val ∈ B.patch i at hs
    exact ⟨h.1,h.2,show j s = j t by simp [j,hs,hi]⟩
  · funext s
    dsimp only [Function.comp_apply,collapse]
    rw [Factor.join_patch]

/-- The same descended map works in every chart and for every plot test,
including maps to targets with no global coordinates. -/
theorem descend_plots {R : Type*} (u : Chain a A B C → R)
    (bal : ∀ x z (p q : Factor a B x z), ∀ v : Bridge a p.mid q.mid,
      p.first.thenTo v = q.first → v.thenTo q.last = p.last →
      u ⟨x,z,p⟩ = u ⟨x,z,q⟩) :
    ∃! f : Total a A C → R, (∀ p : Chain a A B C, f (collapse p) = u p) ∧
      ∀ (E : Type) [TopologicalSpace E] (t : E)
        (L : (E → G) → Prop) (P : (E → X) → Prop) (Q : (E → R) → Prop),
        L (fun _ => 1) → (∀ x, P x → ContinuousAt x t) →
        (∀ g h, L g → L h → L (fun s => g s * h s)) →
        ((∀ v : E → Total a A C, ArrowPlot t L P v → Q (f ∘ v)) ↔
         (∀ w : E → Chain a A B C, PairPlot t L P w → Q (u ∘ w))) := by
  have d (x : Point A) (z : Point C) :=
    Factor.descent (fun p : Factor a B x z => u ⟨x,z,p⟩) (bal x z)
  let f := fun p : Total a A C => (d p.1 p.2.1).exists.choose p.2.2
  have eq (p : Chain a A B C) : f (collapse p) = u p :=
    (d p.1 p.2.1).exists.choose_spec p.2.2
  refine ⟨f,⟨eq,?_⟩,?_⟩
  · intro E _ t L P Q unit cont mul
    have e : f ∘ (collapse (B := B)) = u := funext eq
    rw [← e]
    constructor
    · exact fun h w hw => h _ (multiply_plot t L P mul w hw)
    · intro h v hv
      obtain ⟨w,hw,rfl⟩ := lift_plot B t L P unit cont v hv
      exact h w hw
  · intro g hg
    funext p
    exact congrFun ((d p.1 p.2.1).unique (y₁ := fun h => g ⟨p.1,p.2.1,h⟩)
      (fun q => hg.1 ⟨p.1,p.2.1,q⟩) (d p.1 p.2.1).exists.choose_spec) p.2.2
end Orbifolds.OrbitAtlas
