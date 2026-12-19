import Applications.Orbifolds.FormalCircle
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Principal open charts, their matching pullbacks and balanced composition. -/
noncomputable section
namespace Orbifolds.FormalCircle
open CategoryTheory SquareKit SmoothPresentationSite SmoothGeometricKL SmoothOpenSite
open scoped ContDiff

def Inside (i : Bool) (x : ℝ) := if i then -1 < x else x < 2

def gate (i : Bool) : SmoothAlgebra.Operation 1 :=
  ⟨fun x => expNegInvGlue (if i then x 0 + 1 else 2 - x 0),by
    apply expNegInvGlue.contDiff.comp
    cases i <;> simp <;> fun_prop⟩

variable {A B : Code}
def Patch (A : Code) (i : Bool) (z : Vec (Carrier A)) : Prop :=
  ∀ h : SmoothAlgebra.Hom (Carrier A) ℝ, Inside i (h z.1)

def window (A : Code) (z : Vec (Carrier A)) (i : Bool) :=
  SmoothAlgebra.act (gate i) (fun _ => z.1)

theorem window_test (h : SmoothAlgebra.Hom (Carrier A) ℝ) (z : Vec (Carrier A)) (i : Bool) :
    h (window A z i) ≠ 0 ↔ Inside i (h z.1) := by
  unfold window
  rw [h.map_act]
  change expNegInvGlue (if i then h z.1 + 1 else 2 - h z.1) ≠ 0 ↔ _
  cases i <;> simp [Inside]
  constructor <;> intro <;> linarith

theorem covers (A : Code) (z : Vec (Carrier A)) :
    SmoothAlgebra.OpenCover.Covers (window A z) := by
  intro h
  by_cases e : -1 < h z.1
  · exact ⟨true,(window_test h z true).mpr e⟩
  · exact ⟨false,(window_test h z false).mpr (show h z.1 < 2 by linarith)⟩

theorem on_window (f : A ⟶ B) (i : Bool) (z : Vec (Carrier A))
    (e : IsUnit (ringMap f (window A z i))) : Patch B i (push (ringMap f) z) := by
  intro h
  exact (window_test (SmoothAlgebra.Hom.comp h (smoothMap f)) z i).mp
    (e.map h.toAlgHom.toRingHom).ne_zero

theorem restrict_patch (f : A ⟶ B) (i : Bool) (z : Vec (Carrier A)) (e : Patch A i z) :
    Patch B i (push (ringMap f) z) :=
  fun h => e (SmoothAlgebra.Hom.comp h (smoothMap f))

theorem patch_dual (A : Code) (i : Bool) (z : Vec (Carrier (dual A))) :
    Patch (dual A) i z ↔ Patch A i (planes A z).1 := by
  have e : (planes A z).1.1 = smoothMap (dualZero A) z.1 := (dualZero_actual A _).symm
  unfold Patch
  rw [e]
  constructor
  · exact fun h k => h (SmoothAlgebra.Hom.comp k (smoothMap (dualZero A)))
  · intro h k
    obtain ⟨r,rfl⟩ := (dualRealPointEquiv A).symm.surjective k
    exact h r

variable {R : Type} [CommRing R]

theorem unit_act (z : Vec R) : act (unit R) z = z := by simp [act,unit]

theorem mul_act (g h : Rot R) (z : Vec R) : act (mul g h) z = act g (act h z) := by
  ext <;> simp only [act,mul] <;> ring

instance : CommGroup (Rot R) where
  mul := mul
  one := unit R
  inv := inv
  one_mul g := by change mul (unit _) g = g; ext <;> simp [mul,unit]
  mul_one g := by change mul g (unit _) = g; ext <;> simp [mul,unit]
  mul_assoc g h k := by change mul (mul g h) k = mul g (mul h k); ext <;> simp [mul] <;> ring
  mul_comm g h := by change mul g h = mul h g; ext <;> simp [mul] <;> ring
  inv_mul_cancel g := by
    change mul (inv g) g = unit _
    apply Rot.ext
    · change g.x*g.x - -g.y*g.y = 1
      linear_combination g.norm
    · change -g.y*g.x+g.x*g.y = 0
      ring

def ordinary (R : Type) [CommRing R] : OrbitAtlas.Action (Rot R) (Vec R) :=
  ⟨act,unit_act,mul_act⟩

abbrev Jet (R : Type) [CommRing R] := Rot R × Multiplicative R

def lifted (R : Type) [CommRing R] : OrbitAtlas.Action (Jet R) (Vec R × Vec R) where
  act g p := (act g.1 p.1,velocity g.1 g.2.toAdd p.1 p.2)
  unit p := by
    change (act (unit _) p.1,velocity (unit _) 0 p.1 p.2) = _
    simp [velocity,unit_act]
  mul g h p := by
    change (act (mul g.1 h.1) p.1,velocity (mul g.1 h.1) (g.2.toAdd+h.2.toAdd) p.1 p.2) = _
    refine Prod.ext (mul_act _ _ _) ?_
    simp only [velocity,act,mul]
    ext <;> ring


theorem covering (A : Code) (z : Vec (Carrier A)) :
    principalSieve A (window A z) ∈ SmoothOpenSite.topology (Opposite.op A) :=
  principal_covering A _ (covers A z)

open OrbitAtlas
variable {G H X Y : Type} [Group G] [Group H]

/-- Sections with fixed outside chart indices. An entire stage need
not fit in one chart. -/
structure ChartAction (G X : Type) [Group G] extends Action G X where
  Localizes : Bool → X → Prop

namespace ChartAction
variable (a : ChartAction G X) (b : ChartAction H Y) (i j k : Bool)

def Arrows := {p : G × X // a.Localizes i p.2 ∧ a.Localizes j (a.act p.1 p.2)}

def Matching := {p : a.Arrows i j × a.Arrows j k //
  a.act p.1.val.1 p.1.val.2 = p.2.val.2}

def join (p : a.Matching i j k) : a.Arrows i k :=
  ⟨(p.val.2.val.1*p.val.1.val.1,p.val.1.val.2),p.val.1.property.1,by
    rw [a.mul,p.property]; exact p.val.2.property.2⟩

def insert (f : a.Arrows i k) : a.Matching i i k :=
  ⟨(⟨(1,f.val.2),f.property.1,by rw [a.unit]; exact f.property.1⟩,f),a.unit _⟩

theorem split_join (f : a.Arrows i k) : a.join i i k (a.insert i k f) = f :=
  Subtype.ext (Prod.ext (mul_one _) rfl)

variable {a b i j k}

structure Comparison (a : ChartAction G X) (b : ChartAction H Y) where
  labels : G ≃* H
  points : X ≃ Y
  target : ∀ g z, points (a.act g z) = b.act (labels g) (points z)
  domain : ∀ i z, a.Localizes i z ↔ b.Localizes i (points z)

namespace Comparison
variable (e : Comparison a b)

def arrow (i j : Bool) : a.Arrows i j ≃ b.Arrows i j :=
  (e.labels.toEquiv.prodCongr e.points).subtypeEquiv fun p => by
    change _ ↔ b.Localizes i (e.points p.2) ∧ b.Localizes j (b.act (e.labels p.1) (e.points p.2))
    rw [← e.target,← e.domain,← e.domain]

def pullback (i j k : Bool) : a.Matching i j k ≃ b.Matching i j k :=
  ((e.arrow i j).prodCongr (e.arrow j k)).subtypeEquiv fun p => by
    change _ ↔ b.act (e.labels p.1.val.1) (e.points p.1.val.2) = e.points p.2.val.2
    rw [← e.target,e.points.injective.eq_iff]

theorem first (p : a.Matching i j k) : (e.pullback i j k p).val.1 = e.arrow i j p.val.1 := rfl
theorem second (p : a.Matching i j k) : (e.pullback i j k p).val.2 = e.arrow j k p.val.2 := rfl

theorem product (p : a.Matching i j k) :
    e.arrow i k (a.join i j k p) = b.join i j k (e.pullback i j k p) :=
  Subtype.ext (Prod.ext (e.labels.map_mul _ _) rfl)

end Comparison

/-- Keep the label of the middle change. Its first equation determines
it uniquely even when the middle object has isotropy. -/
def Rel (p : a.Matching i j k) {l : Bool} (q : a.Matching i l k) : Prop :=
  p.val.1.val.2 = q.val.1.val.2 ∧
    ∃! u : G, u*p.val.1.val.1 = q.val.1.val.1 ∧
      q.val.2.val.1*u = p.val.2.val.1 ∧ a.act u p.val.2.val.2 = q.val.2.val.2

theorem balanced (p : a.Matching i j k) {l : Bool} (q : a.Matching i l k) :
    a.join i j k p = a.join i l k q ↔ Rel p q := by
  constructor
  · intro h
    have s : p.val.1.val.2 = q.val.1.val.2 := congrArg (fun f => f.val.2) h
    have t : p.val.2.val.1*p.val.1.val.1 = q.val.2.val.1*q.val.1.val.1 :=
      congrArg (fun f => f.val.1) h
    let u := q.val.1.val.1 * p.val.1.val.1⁻¹
    have e : u*p.val.1.val.1 = q.val.1.val.1 := inv_mul_cancel_right _ _
    refine ⟨s,u,⟨e,mul_right_cancel (show _ * p.val.1.val.1 = _ from ?_),?_⟩,?_⟩
    · rw [mul_assoc,e,t]
    · rw [← p.property,← a.mul,e,s,q.property]
    · intro v hv
      exact mul_right_cancel (hv.1.trans e.symm)
  · rintro ⟨s,u,⟨l,r,_⟩,_⟩
    refine Subtype.ext (Prod.ext ?_ s)
    change p.val.2.val.1 * p.val.1.val.1 = q.val.2.val.1 * q.val.1.val.1
    rw [← r,mul_assoc,l]

abbrev Factors (a : ChartAction G X) (i k : Bool) := Σ j, a.Matching i j k

theorem descend {W : Type*} (u : a.Factors i k → W)
    (h : ∀ p q : a.Factors i k, Rel p.2 q.2 → u p = u q) :
    ∃! f : a.Arrows i k → W, ∀ p : a.Factors i k, f (a.join i p.1 k p.2) = u p := by
  refine ⟨fun g => u ⟨i,a.insert i k g⟩,fun p =>
    h _ _ ((balanced _ _).mp (a.split_join _ _ _)),?_⟩
  intro g e
  funext f
  simpa only [split_join] using e ⟨i,a.insert i k f⟩

theorem Comparison.change_middle (e : Comparison a b) (p : a.Matching i j k)
    {l : Bool} (q : a.Matching i l k) :
    Rel p q ↔ Rel (e.pullback i j k p) (e.pullback i l k q) := by
  rw [← balanced,← balanced,← e.product,← e.product,e.arrow _ _ |>.injective.eq_iff]
end ChartAction


def ordinaryCharts (A : Code) : ChartAction (Rot (Carrier A)) (Vec (Carrier A)) :=
  ⟨ordinary _,Patch A⟩

def tangentCharts (A : Code) :
    ChartAction (Jet (Carrier A)) (Vec (Carrier A) × Vec (Carrier A)) :=
  ⟨lifted _,fun i z => Patch A i z.1⟩

def extend (A : Code) :
    ChartAction.Comparison (ordinaryCharts (dual A)) (tangentCharts A) where
  labels := {
    toFun g := ((rotations A g).1,Multiplicative.ofAdd (rotations A g).2)
    invFun p := (rotations A).symm (p.1,p.2.toAdd)
    left_inv g := (rotations A).symm_apply_apply g
    right_inv p := by dsimp only; rw [Equiv.apply_symm_apply]; rfl
    map_mul' g h := by
      change ((rotations A (mul g h)).1,Multiplicative.ofAdd (rotations A (mul g h)).2) = _
      rw [stage_mul]; rfl }
  points := planes A
  target := stage_act A
  domain := patch_dual A

open Complex

def complex : Vec ℝ ≃ ℂ where
  toFun p := ⟨p.1,p.2⟩
  invFun z := (z.re,z.im)
  left_inv _ := rfl
  right_inv _ := rfl

def circle : Rot ℝ ≃* Circle where
  toFun g := ⟨complex (g.x,g.y),by
    apply mem_sphere_zero_iff_norm.mpr
    rw [Complex.norm_def,show normSq (complex (g.x,g.y)) = 1 from g.norm,Real.sqrt_one]⟩
  invFun z := ⟨(z : ℂ).re,(z : ℂ).im,by
    change normSq (z : ℂ) = 1
    rw [normSq_eq_norm_sq,Circle.norm_coe,one_pow]⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' g h := by
    apply Subtype.ext
    change complex ((mul g h).x,(mul g h).y) = complex (g.x,g.y) * complex (h.x,h.y)
    apply Complex.ext <;> simp [complex,mul]; ring

theorem complex_act (g : Rot ℝ) (z : Vec ℝ) :
    complex (act g z) = (circle g : ℂ)*complex z := by
  change complex (act g z) = complex (g.x,g.y) * complex z
  apply Complex.ext <;> simp [act,complex]; ring

theorem complex_velocity (g : Rot ℝ) (a : ℝ) (z v : Vec ℝ) :
    complex (velocity g a z v) = OrbitCore.target (circle g) a (complex z) (complex v) := by
  rw [velocity,complex_act,OrbitCore.target,OrbitCore.apply_anchor]
  congr 1
  apply Complex.ext <;> simp [complex]; ring

def real : Carrier (free 0) ≃+* ℝ where
  toFun := realEvaluation
  invFun := SmoothAlgebra.DualExtension.realHom
  left_inv x := congrArg (fun f => SmoothAlgebra.Hom.toFun f x) realEvaluation_inverse
  right_inv x := congrArg (fun f => SmoothAlgebra.Hom.toFun f x)
    ((SmoothAlgebra.DualExtension.realHom_unique
      (SmoothAlgebra.Hom.comp realEvaluation SmoothAlgebra.DualExtension.realHom)).trans
      (SmoothAlgebra.DualExtension.realHom_unique SmoothAlgebra.Hom.ident).symm)
  map_add' := realEvaluation.map_add
  map_mul' := realEvaluation.map_mul

def realPlane : Vec (Carrier (free 0)) ≃ ℂ :=
  (Equiv.prodCongr real.toEquiv real.toEquiv).trans complex

def realLabel : Rot (Carrier (free 0)) ≃* Circle where
  toEquiv := (change real).trans circle.toEquiv
  map_mul' g h := (congrArg circle (map_mul real.toRingHom g h)).trans (circle.map_mul _ _)

theorem real_patch (i : Bool) (z : Vec (Carrier (free 0))) :
    Patch (free 0) i z ↔ Inside i (realPlane z).re := by
  refine ⟨fun h => h realEvaluation, fun h k => ?_⟩
  have e : k = realEvaluation := by
    have l := SmoothAlgebra.DualExtension.realHom_unique
      (SmoothAlgebra.Hom.comp k (SmoothAlgebra.DualExtension.realHom : SmoothAlgebra.Hom ℝ (Carrier (free 0))))
    have r := SmoothAlgebra.DualExtension.realHom_unique (SmoothAlgebra.Hom.ident (A := ℝ))
    have u := congrArg (fun f => SmoothAlgebra.Hom.comp f realEvaluation) (l.trans r.symm)
    rw [← SmoothAlgebra.Hom.comp_assoc,realEvaluation_inverse] at u
    exact u
  rw [e]
  exact h

def classical : ChartAction Circle ℂ := ⟨OrbitCore.original,fun i z => Inside i z.re⟩

def classicalTangent : ChartAction OrbitCore.Speed OrbitCore.Plane :=
  ⟨OrbitCore.tangent,fun i z => Inside i z.1.re⟩

def realize : ChartAction.Comparison (ordinaryCharts (free 0)) classical where
  labels := realLabel
  points := realPlane
  target g z := (congrArg complex (map_act real.toRingHom g z)).trans (complex_act _ _)
  domain := real_patch

def realizeTangent : ChartAction.Comparison (tangentCharts (free 0)) classicalTangent where
  labels := {
    toFun g := (realLabel g.1,Multiplicative.ofAdd (real g.2.toAdd))
    invFun h := (realLabel.symm h.1,Multiplicative.ofAdd (real.symm h.2.toAdd))
    left_inv g := Prod.ext (realLabel.symm_apply_apply _) (congrArg Multiplicative.ofAdd (real.symm_apply_apply _))
    right_inv g := Prod.ext (realLabel.apply_symm_apply _) (congrArg Multiplicative.ofAdd (real.apply_symm_apply _))
    map_mul' g h := Prod.ext (realLabel.map_mul _ _) (congrArg Multiplicative.ofAdd (real.map_add _ _)) }
  points := realPlane.prodCongr realPlane
  target g p := by
    refine Prod.ext (realize.target g.1 p.1) ?_
    change realPlane (velocity g.1 g.2.toAdd p.1 p.2) =
      OrbitCore.target (realLabel g.1) (real g.2.toAdd) (realPlane p.1) (realPlane p.2)
    rw [velocity]
    have h := realize.target g.1 (p.2.1 - g.2.toAdd*p.1.2,p.2.2 + g.2.toAdd*p.1.1)
    refine h.trans ?_
    change _ * realPlane _ = _ * (_ + OrbitCore.anchor _ _)
    congr 1
    apply Complex.ext <;> simp [realPlane,complex,OrbitCore.apply_anchor]; ring
  domain i z := real_patch i z.1

namespace ChartAction.Comparison
variable {a : ChartAction G X} {b : ChartAction H Y} {i j k : Bool}

def transport (e : Comparison a b) (p : a.Factors i k) : b.Factors i k :=
  ⟨p.1,e.pullback i p.1 k p.2⟩

/-- Agreement before descent determines the map on the whole quotient. -/
theorem after_descent (e : Comparison a b) {W : Type*}
    (u : a.Factors i k → W) (v : b.Factors i k → W)
    (hu : ∀ p q, Rel p.2 q.2 → u p = u q) (hv : ∀ p q, Rel p.2 q.2 → v p = v q)
    (agree : ∀ p, u p = v (e.transport p)) :
    (descend u hu).exists.choose = (descend v hv).exists.choose ∘ e.arrow i k := by
  symm
  apply (descend u hu).unique _ (descend u hu).exists.choose_spec
  intro p
  rw [Function.comp_apply,e.product,agree]
  exact (descend v hv).exists.choose_spec (e.transport p)

theorem middle (e : Comparison a b) (p : a.Matching i j k) :
    b.act (e.pullback i j k p).val.1.val.1 (e.pullback i j k p).val.1.val.2 =
      e.points p.val.2.val.2 :=
  (e.target _ _).symm.trans (congrArg e.points p.property)

def trans {L Z : Type} [Group L] {c : ChartAction L Z}
    (e : Comparison a b) (f : Comparison b c) : Comparison a c where
  labels := e.labels.trans f.labels
  points := e.points.trans f.points
  domain i z := (e.domain i z).trans (f.domain i _)
  target g z := (congrArg f.points (e.target g z)).trans (f.target _ _)
end ChartAction.Comparison

def atPoint : ChartAction.Comparison (ordinaryCharts (dual (free 0))) classicalTangent :=
  (extend _).trans realizeTangent

theorem stages {A B : Code} (f : A ⟶ B) (i j : Bool)
    (p : (ordinaryCharts A).Arrows i j) :
    Patch B i (push (ringMap f) p.val.2) ∧
      Patch B j (act (map (ringMap f) p.val.1) (push (ringMap f) p.val.2)) := by
  rw [← map_act]
  exact ⟨restrict_patch f i _ p.property.1,restrict_patch f j _ p.property.2⟩

theorem same_real_points (A : Code) (g h : Rot (Carrier (dual A)))
    (e : (rotations A g).1 = (rotations A h).1)
    (k : SmoothAlgebra.Hom (Carrier (dual A)) ℝ) :
    map k.toAlgHom.toRingHom g = map k.toAlgHom.toRingHom h := by
  obtain ⟨l,rfl⟩ := (dualRealPointEquiv A).symm.surjective k
  have m (x : Carrier (dual A)) :
      (dualRealPointEquiv A).symm l x = l (actual A x).fst :=
    congrArg l (dualZero_actual A x)
  exact Rot.ext ((m g.x).trans ((congrArg l (congrArg Rot.x e)).trans (m h.x).symm))
    ((m g.y).trans ((congrArg l (congrArg Rot.y e)).trans (m h.y).symm))
end Orbifolds.FormalCircle
