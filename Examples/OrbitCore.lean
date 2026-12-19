import Applications.Orbifolds.OrbitFamilies

/-! The origin and a free orbit in a two-chart refinement. -/
noncomputable section
namespace Examples.OrbitCore
open Orbifolds.OrbitAtlas Orbifolds.OrbitCore Complex

def cover : Atlas ℂ where
  Index := Bool
  patch i := if i then {z | -1 < z.re} else {z | z.re < 2}
  isOpen i := by
    cases i
    · exact isOpen_lt continuous_re continuous_const
    · exact isOpen_lt continuous_const continuous_re
  cover z := by
    by_cases h : -1 < z.re
    · exact ⟨true,h⟩
    · exact ⟨false,show z.re < 2 by linarith⟩

def start (i : Bool) : Point cover := ⟨i,0,by cases i <;> simp [cover]⟩
def away (i : Bool) : Point cover := ⟨i,1,by
  cases i
  · change (1 : ℂ).re < 2
    norm_num
  · change -1 < (1 : ℂ).re
    norm_num⟩
def atZero (i : Bool) : Point (lifted cover) := ⟨i,(0,0),(start i).mem⟩

def rotate (g : Circle) : Bridge original (start false) (start true) :=
  ⟨g,mul_zero _⟩

def spin (a : ℝ) : Bridge tangent (atZero false) (atZero true) :=
  ⟨(1,Multiplicative.ofAdd a),by simp [tangent,target,atZero,apply_anchor]⟩

theorem distinct : Function.Injective spin := by
  intro a b h
  exact congrArg (fun f => f.label.2.toAdd) h

theorem hidden (a b : ℝ) : project (spin a) = project (spin b) := Bridge.ext rfl

theorem free_label (f : Bridge original (away false) (away true)) : f.label = 1 := by
  apply Subtype.ext
  have e : (f.label : ℂ) * 1 = 1 := f.receipt
  simpa using e

theorem lost : cls 1 I = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨1,by simp [apply_anchor]⟩

theorem survives : cls 1 1 ≠ 0 := by
  intro h
  have m := (Submodule.Quotient.mk_eq_zero _).mp h
  rw [radial_kernel one_ne_zero,LinearMap.mem_ker,radial_apply] at m
  simp at m

def fixedPlane := fixedNormal
def awayLine := freeNormal (z := 1) one_ne_zero

theorem overlap (a b : ℝ) :
    ∃! u : Bridge tangent (atZero true) (atZero true),
      (spin a).thenTo u = spin b := Bridge.principal _ _


theorem factor_unique (p q : Factor tangent (lifted cover) (atZero false) (atZero true)) :
    p.join = q.join ↔
      ∃! u : Bridge tangent p.mid q.mid, p.first.thenTo u = q.first ∧ u.thenTo q.last = p.last :=
  Factor.balanced _ _

theorem factors (a : ℝ) :
    (Factor.split (lifted cover) (spin a)).join = spin a := Factor.join_split _ _

theorem recover (f : Bridge tangent (atZero false) (atZero true)) :
    ∃! l : Bridge tangent (atZero false) (atZero true) → ℝ,
      ∀ p : Factor tangent (lifted cover) (atZero false) (atZero true),
        l p.join = p.first.label.2.toAdd + p.last.label.2.toAdd - f.label.2.toAdd := by
  apply Factor.descent
  intro p q u h k
  rw [← h,← k,tangent_join,tangent_join]
  abel

open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

open Filter
open scoped Topology
theorem tangent_descent (t : E) (i j : Bool) (out : Speed → Plane → ℝ)
    (two : (lifted cover).Index → Speed → Speed → Plane → ℝ)
    (factor : ∀ l g h x, x ∈ (lifted cover).patch i →
      tangent.act (g*h) x ∈ (lifted cover).patch j →
      tangent.act h x ∈ (lifted cover).patch l → two l g h x = out (g*h) x)
    (smooth : ∀ l g h x, SmoothSpeed t g → SmoothSpeed t h → ContDiffAt ℝ ∞ x t →
      (∀ᶠ s in 𝓝 t, x s ∈ (lifted cover).patch i ∧
        tangent.act (g s*h s) (x s) ∈ (lifted cover).patch j ∧
        tangent.act (h s) (x s) ∈ (lifted cover).patch l) →
        ContDiffAt ℝ ∞ (fun s => two l (g s) (h s) (x s)) t) :
    ∀ k x, SmoothSpeed t k → ContDiffAt ℝ ∞ x t →
      (∀ᶠ s in 𝓝 t, x s ∈ (lifted cover).patch i ∧
        tangent.act (k s) (x s) ∈ (lifted cover).patch j) →
      ContDiffAt ℝ ∞ (fun s => out (k s) (x s)) t :=
  (smooth_quotient tangent (lifted cover) ((lifted cover).patch i)
    ((lifted cover).patch j) t (SmoothSpeed t)
    (fun x => ContDiffAt ℝ ∞ x t) ⟨contDiffAt_const,contDiffAt_const⟩
    (speed_mul t) (fun _ hx => hx.continuousAt) out two factor).mpr smooth

def OrdinaryLabel (t : E) (k : E → Circle) := ContDiffAt ℝ ∞ (fun s => (k s : ℂ)) t

theorem ordinary_descent (t : E) (i j : Bool) (out : Circle → ℂ → ℝ)
    (two : cover.Index → Circle → Circle → ℂ → ℝ)
    (factor : ∀ l g h x, x ∈ cover.patch i →
      original.act (g*h) x ∈ cover.patch j →
      original.act h x ∈ cover.patch l → two l g h x = out (g*h) x)
    (smooth : ∀ l g h x, OrdinaryLabel t g → OrdinaryLabel t h → ContDiffAt ℝ ∞ x t →
      (∀ᶠ s in 𝓝 t, x s ∈ cover.patch i ∧
        original.act (g s*h s) (x s) ∈ cover.patch j ∧
        original.act (h s) (x s) ∈ cover.patch l) →
        ContDiffAt ℝ ∞ (fun s => two l (g s) (h s) (x s)) t) :
    ∀ k x, OrdinaryLabel t k → ContDiffAt ℝ ∞ x t →
      (∀ᶠ s in 𝓝 t, x s ∈ cover.patch i ∧
        original.act (k s) (x s) ∈ cover.patch j) →
      ContDiffAt ℝ ∞ (fun s => out (k s) (x s)) t :=
  (smooth_quotient original cover (cover.patch i)
    (cover.patch j) t (OrdinaryLabel t)
    (fun x => ContDiffAt ℝ ∞ x t) contDiffAt_const
    (fun _ _ g h => ContDiffAt.mul g h) (fun _ hx => hx.continuousAt) out two factor).mpr smooth
end Examples.OrbitCore

namespace Examples.OrbitCore
open Orbifolds.OrbitAtlas Orbifolds.OrbitCore Complex

theorem free_speed {a b : ℝ}
    (h : tangent.act (1,Multiplicative.ofAdd a) (1,0) =
      tangent.act (1,Multiplicative.ofAdd b) (1,0)) : a = b := by
  apply LinearMap.ker_eq_bot.mp (free (z := 1) one_ne_zero)
  simpa [tangent,target] using congrArg Prod.snd h

theorem angular_speed (f : ℝ → Circle) (v : ℂ)
    (h : HasDerivAt (fun t => (f t : ℂ)) v 0) :
    ∃! a : ℝ, anchor (f 0) a = v := angular f v h

theorem overlap_recovery (a : ℝ) :
    ∃! u : Bridge tangent (atZero false) (atZero false),
      u.thenTo (spin a) = spin 0 := Bridge.principal' _ _

theorem transverse (a : ℝ) :
    cls 1 (target 1 a 1 1) = cls 1 1 := by
  have e := forget_speed 1 a 1 1
  rw [transport_cls] at e
  rw [Circle.coe_one,one_mul] at e
  exact e
end Examples.OrbitCore

namespace Examples.OrbitCore
open Orbifolds.OrbitAtlas Orbifolds.OrbitCore

def bridgeCharts := coordinates tangent (lifted cover) (lifted cover)

theorem patches (i j l : (lifted cover).Index) :
    IsOpen (domain tangent (lifted cover) (lifted cover) i j) ∧
    IsOpen (pairs tangent (lifted cover) (lifted cover) (lifted cover) i j l) :=
  ⟨lifted_open cover cover i j,
    pairs_open _ _ _ _ _ _ _ tangent_continuous⟩

theorem quotient_test (i j : (lifted cover).Index)
    (s : Set ↥(domain tangent (lifted cover) (lifted cover) i j)) :
    IsOpen s ↔ ∀ l, IsOpen
      (productChart tangent (lifted cover) (lifted cover) (lifted cover) i j l ⁻¹' s) :=
  final_topology _ _ _ _ _ _ _

theorem change_of_properness :
    IsCompact ((fun p : Circle × ℂ => (p.2,original.act p.1 p.2)) ⁻¹' {(0,0)}) ∧
    ¬ IsCompact {p : Speed × Plane | p.2 = 0 ∧ tangent.act p.1 p.2 = 0} :=
  ⟨proper_source_target _ isCompact_singleton,tangent_noncompact⟩

theorem fixed_kernel : Stabilizer 0 = ⊤ := stabilizer_fixed

/-- Taking the fibre first admits only the constant zero curve. Taking the
derivative first admits even unit velocity in the kernel. -/
theorem square_fibre :
    HasDerivAt (fun t : ℝ => t*t) 0 0 ∧
    ¬ ∃ f : ℝ → ℝ, (∀ t, f t * f t = 0) ∧ HasDerivAt f 1 0 := by
  refine ⟨by simpa using! (hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' 0),?_⟩
  rintro ⟨f,h,hf⟩
  have e : f = fun _ => 0 := funext fun t => mul_self_eq_zero.mp (h t)
  rw [e] at hf
  exact one_ne_zero (hf.unique (hasDerivAt_const _ _))
end Examples.OrbitCore

namespace Examples.OrbitCore
open Orbifolds.OrbitAtlas Orbifolds.OrbitCore

theorem reassociate (a b c : ℝ) :
    ((spin a).thenTo (spin b).reverse).thenTo (spin c) =
    (spin a).thenTo ((spin b).reverse.thenTo (spin c)) :=
  Bridge.assoc _ _ _

theorem product_projection (a b : ℝ) :
    project ((spin a).thenTo (spin b).reverse) =
      (project (spin a)).thenTo (project (spin b).reverse) :=
  project_join _ _

theorem first_unit (a : ℝ) :
    (spin a).thenTo (spin a).reverse = Bridge.id tangent (atZero false) :=
  Bridge.cancel _

theorem second_unit (a : ℝ) :
    (spin a).reverse.thenTo (spin a) = Bridge.id tangent (atZero true) :=
  Bridge.cancel' _
end Examples.OrbitCore

namespace Examples.OrbitCore
open Orbifolds.OrbitCore Orbifolds.OrbitAtlas Complex
open scoped ContDiff

theorem free_rotation : HasDerivAt (fun t : ℝ => (Circle.exp t : ℂ)) I 0 := by
  simpa [target,apply_anchor] using differentiated 1 1 1 0

theorem opposite_speeds (g : Circle) (a : ℝ) :
    HasDerivAt (fun t : ℝ =>
      ((g⁻¹ : Circle) : ℂ) * (Circle.exp (t * -a) : ℂ) *
      ((g : ℂ) * (Circle.exp (t * a) : ℂ))) 0 0 := by
  simpa using differentiated_product g g⁻¹ a (-a)

theorem two_rotations (g h : Circle) :
    transport h (g * (1 : ℂ)) (transport g 1 (cls 1 1)) =
      cls (h * (g * (1 : ℂ))) ((↑(h*g) : ℂ) * 1) := by
  rw [follow,transport_cls,cast_cls]

theorem division {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : E) (g : E → Speed) (x : E → Plane)
    (u : SmoothSpeed t g) (v : ContDiffAt ℝ ∞ x t) :
    ContDiffAt ℝ ∞ (fun s => tangent.act (g s)⁻¹ (x s)) t :=
  speed_act t _ x (speed_inv t g u) v
end Examples.OrbitCore


namespace Examples.OrbitCore
open Orbifolds.OrbitAtlas Orbifolds.OrbitCore
open scoped ContDiff Topology

local notation "A₀" => lifted cover

theorem overlap_product (a b : ℝ) :
    let p : Chain tangent A₀ A₀ A₀ :=
      ⟨atZero false,atZero false,atZero true,spin a,(spin b).reverse⟩
    let q := pairCoordinates tangent A₀ A₀ A₀ p
    bridgeCharts ⟨atZero false,atZero false,(spin a).thenTo (spin b).reverse⟩ =
      ⟨q.1,q.2.1,productChart tangent A₀ A₀ A₀ q.1 q.2.1 q.2.2.1 q.2.2.2⟩ := by
  intro p q
  exact chart_join _ _ _ _ p

theorem speed_descends (t : ℝ) :
    ∃ f : (Σ x : Point A₀, Σ z : Point A₀, Bridge tangent x z) → ℝ,
      ∀ p : Chain tangent A₀ A₀ A₀, f ⟨p.1,p.2.1,p.2.2.join⟩ =
        p.2.2.last.label.2.toAdd + p.2.2.first.label.2.toAdd := by
  let u := fun p : Chain tangent A₀ A₀ A₀ => p.2.2.join.label.2.toAdd
  obtain ⟨f,hf,_⟩ := smooth_descent tangent A₀ A₀ A₀ false true t
    (SmoothSpeed t) (fun x => ContDiffAt ℝ ∞ x t) ⟨contDiffAt_const,contDiffAt_const⟩
    (speed_mul t) (fun _ hx => hx.continuousAt) u
    (fun _ _ p q v h k => congrArg (fun b => b.label.2.toAdd)
      ((Factor.balanced p q).mpr ⟨v,⟨h,k⟩,fun w hw =>
        (Bridge.principal p.first q.first).unique hw.1 h⟩))
    (fun _ g h _ => g.2.toAdd + h.2.toAdd) (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ hg hh _ _ => hg.2.add hh.2)
  exact ⟨f,hf.1⟩

theorem moving_middle (a b : ℝ) :
    ∃ (p q : ℝ → Circle) (x : ℝ → ℂ),
      (∀ᶠ t in 𝓝 0, (p t,q t,x t) ∈ pairs original cover cover cover false false true) ∧
      HasDerivAt (fun t => (q t : ℂ) * x t) (target 1 b 1 0) 0 ∧
      HasDerivAt (fun t => ((p t * q t : Circle) : ℂ)) (anchor 1 (a+b)) 0 := by
  obtain ⟨p,q,x,mem,hp,hq,hx,dp,dq,dx⟩ :=
    (pair_velocity cover cover cover false false true 1 1 a b 1 0).mp
      ⟨⟨(away false).mem,by simpa [tangent,lifted,away] using (away false).mem⟩,
        by simpa [tangent,lifted,away] using (away true).mem⟩
  refine ⟨p,q,x,mem,?_⟩
  rw [← hp] at dp
  rw [← hq] at dq
  simpa [hp,hq,hx] using pair_derivatives p q x a b 0 dp dq dx
end Examples.OrbitCore

namespace Examples.OrbitCore
open Orbifolds.OrbitAtlas Orbifolds.OrbitCore
open scoped ContDiff

local notation "V₀" => lifted cover

def invert (p : Total tangent V₀ V₀) : Total tangent V₀ V₀ :=
  ⟨p.2.1,p.1,p.2.2.reverse⟩

/-- The target is the mixed-arrow space, including its patch indices.
Inverting the composite gives a nonconstant map into this target. -/
theorem smooth_inverse :
    ∃! f : Total tangent V₀ V₀ → Total tangent V₀ V₀,
      (∀ p : Chain tangent V₀ V₀ V₀, f (collapse p) = invert (collapse p)) ∧
      ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : E)
        (v : E → Total tangent V₀ V₀),
        ArrowPlot t (SmoothSpeed t) (fun x => ContDiffAt ℝ ∞ x t) v →
        ArrowPlot t (SmoothSpeed t) (fun x => ContDiffAt ℝ ∞ x t) (f ∘ v) := by
  obtain ⟨f,⟨fac,test⟩,_⟩ := descend_plots (fun p : Chain tangent V₀ V₀ V₀ => invert (collapse p))
    (by
      intro x z p q b e h
      have u := (Factor.balanced p q).mpr ⟨b,⟨e,h⟩,fun _ k =>
        (Bridge.principal p.first q.first).unique k.1 e⟩
      exact congrArg (fun g : Bridge tangent x z => invert ⟨x,z,g⟩) u)
  refine ⟨f,⟨fac,?_⟩,?_⟩
  · intro E _ _ t
    apply (test E t (SmoothSpeed t) (fun x => ContDiffAt ℝ ∞ x t)
      (ArrowPlot (a := tangent) (A := V₀) (C := V₀) t (SmoothSpeed t)
        (fun x => ContDiffAt ℝ ∞ x t))
      ⟨contDiffAt_const,contDiffAt_const⟩ (fun _ hx => hx.continuousAt) (speed_mul t)).mpr
    intro w hw
    have h := multiply_plot t _ _ (speed_mul t) w hw
    refine ⟨speed_inv t _ h.1,?_,h.2.2.mono fun _ s => ⟨s.2,s.1⟩⟩
    have e := speed_act t _ _ h.1 h.2.1
    have r : (fun s => tangent.act (collapse (w s)).2.2.label (collapse (w s)).1.val) =
        fun s => (collapse (w s)).2.1.val :=
      funext fun s => (collapse (w s)).2.2.receipt
    simp only [Function.comp_apply] at e
    rw [r] at e
    exact e
  · intro g hg
    funext v
    let p : Chain tangent V₀ V₀ V₀ := ⟨v.1,v.2.1,Factor.split V₀ v.2.2⟩
    have e : collapse p = v := by simp only [collapse,p,Factor.join_split]
    rw [← e,hg.1,fac]
end Examples.OrbitCore

namespace Examples.OrbitCore
open CategoryTheory SquareKit SmoothPresentationSite SheafGroupoid Corner
open Orbifolds.OrbitAtlas Orbifolds.OrbitCore Orbifolds.OrbitAtlas.Observed
open scoped ContDiff
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def whole : Atlas ℂ where
  Index := Unit
  patch _ := Set.univ
  isOpen _ := isOpen_univ
  cover _ := ⟨(),trivial⟩

local notation "V₀" => lifted cover
local notation "W₀" => lifted whole

variable {U V : Siteᵒᵖ}

def origin : Point W₀ := ⟨(),(0,0),trivial⟩
def crossing (a : ℝ) : Bridge tangent (atZero false) origin :=
  ⟨(spin a).label,(spin a).receipt⟩

def startAt (U : Siteᵒᵖ) : Pt U → Point V₀ := fun _ => atZero false
def endAt (U : Siteᵒᵖ) : Pt U → Point W₀ := fun _ => origin

def moves (a : Pt U → ℝ) (t : Pt U) :
    Bridge tangent (startAt U t) (endAt U t) := crossing (a t)
def back (a : Pt U → ℝ) (t : Pt U) :
    Bridge tangent (endAt U t) (startAt U t) := (moves a t).reverse

theorem retained (a b : Pt U → ℝ)
    (e : legs tangent (startAt U) (endAt U) (moves a) =
      legs tangent (startAt U) (endAt U) (moves b)) : a = b := by
  have k := (legs tangent (startAt U) (endAt U)).injective e
  funext t
  exact congrArg (fun p => p.label.2.toAdd) (congrFun k t)

theorem free_family (U : Siteᵒᵖ) (f : Leg (bridge original cover cover)
    (atChart original (fun _ : Pt U => away false))
    (atChart original (fun _ : Pt U => away true))) (t : Pt U) :
    (((legs original (fun _ : Pt U => away false) (fun _ => away true)).symm f) t).label = 1 :=
  free_label _

theorem restrict_moves (a : Pt U → ℝ) (k : U ⟶ V) :
    ((ambient tangent).sectionRestriction k).map (send (moves a)) =
      send (moves (fun t : Pt V => a (t ≫ k.unop))) := changes k (moves a)

theorem balanced_speed {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : E) (k : E → Pt U) (a b : Pt U → ℝ)
    (ha : ContDiffAt ℝ ∞ (a ∘ k) t) (hb : ContDiffAt ℝ ∞ (b ∘ k) t) :
    ArrowPlot t (SmoothSpeed t) (fun x => ContDiffAt ℝ ∞ x t)
      (fun s => (⟨startAt U (k s),startAt U (k s),(tensorLegs tangent W₀
        (startAt U) (startAt U)).symm
        (pair (bridge tangent V₀ W₀) (bridge tangent W₀ V₀)
          (s := atChart tangent (startAt U)) (t := atChart tangent (endAt U))
          (u := atChart tangent (startAt U))
          (legs tangent (startAt U) (endAt U) (moves a))
          (legs tangent (endAt U) (startAt U) (back b))) (k s)⟩ : Total tangent V₀ V₀)) := by
  apply tensor_plot t k _ _ (speed_mul t) (moves a) (back b)
  have c (g : Circle) : ContDiffAt ℝ ∞ (fun _ : E => (g : ℂ)) t := contDiffAt_const
  have d : ContDiffAt ℝ ∞ (fun _ : E => ((0,0) : Plane)) t := contDiffAt_const
  exact ⟨⟨c (1 : Circle)⁻¹,hb.neg⟩,⟨c 1,ha⟩,d,
    Filter.Eventually.of_forall fun _ => ⟨rfl,rfl,rfl⟩⟩

theorem unit_on_chart :
    same tangent (startAt U) (startAt U) (fun t => Bridge.id tangent (startAt U t)) =
      𝟙 (atChart tangent (startAt U)) := same_unit _ _

theorem through_three (a b c : Pt U → ℝ) :
    (Bibundle.associator (bridge tangent V₀ W₀) (bridge tangent W₀ V₀)
      (bridge tangent V₀ W₀)).hom.hom.app
      (Bundle.point (chart tangent W₀).atlasOperations (chart tangent V₀).atlasOperations.objects
        (Bundle.atSection (atChart tangent (startAt U))) (atChart tangent (endAt U)))
      (pair (Bibundle.tensor (bridge tangent V₀ W₀) (bridge tangent W₀ V₀))
        (bridge tangent V₀ W₀)
        (s := atChart tangent (startAt U)) (t := atChart tangent (startAt U))
        (u := atChart tangent (endAt U))
        (tensorLegs tangent W₀ (startAt U) (startAt U)
          (fun t => (moves a t).thenTo (back b t))) (legs tangent (startAt U) (endAt U) (moves c))) =
    pair (bridge tangent V₀ W₀)
      (Bibundle.tensor (bridge tangent W₀ V₀) (bridge tangent V₀ W₀))
      (s := atChart tangent (startAt U)) (t := atChart tangent (endAt U))
      (u := atChart tangent (endAt U))
      (legs tangent (startAt U) (endAt U) (moves a))
      (tensorLegs tangent V₀ (endAt U) (endAt U)
        (fun t => (back b t).thenTo (moves c t))) :=
  Observed.reassociate (moves a) (back b) (moves c)

open Bibundle Bundle

theorem both_units (a : Pt U → ℝ) :
    let x := atChart tangent (startAt U)
    let y := atChart tangent (endAt U)
    let f := legs tangent (startAt U) (endAt U) (moves a)
    let b := bridge tangent V₀ W₀
    let i := identity (chart tangent V₀).atlasOperations
    let j := identity (chart tangent W₀).atlasOperations
    let p := Bundle.point (chart tangent W₀).atlasOperations (chart tangent V₀).atlasOperations.objects
      (atSection x) y
    (leftUnitor b).hom.hom.app p
      (pair i b (s := x) (t := x) (u := y) (identityPoint x) f) =
    (rightUnitor b).hom.hom.app p
      (pair b j (s := x) (t := y) (u := y) f (identityPoint y)) := by
  have l := unit_left (moves a)
  have r := unit_right (moves a)
  simp only [Bridge.left,Bridge.right] at l r
  exact l.trans r.symm

theorem side_actions (a : Pt U → ℝ) :
    let x := atChart tangent (startAt U)
    let y := atChart tangent (endAt U)
    let f := legs tangent (startAt U) (endAt U) (moves a)
    let b := bridge tangent V₀ W₀
    b.left.act (same tangent (startAt U) (startAt U)
        (fun t => (moves a t).thenTo (back a t))) y f =
      b.right.act (atSection x) (same tangent (endAt U) (endAt U)
        (fun t => (back a t).thenTo (moves a t))) f := by
  have l := left_action (fun t => (moves a t).thenTo (back a t)) (moves a)
  have r := right_action (moves a) (fun t => (back a t).thenTo (moves a t))
  simp only [Bridge.assoc] at l
  exact l.trans r.symm
end Examples.OrbitCore
