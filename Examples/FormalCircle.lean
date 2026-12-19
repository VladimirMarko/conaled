import Applications.Orbifolds.CircleCharts
import Examples.OrbitCore

/-! First-order tests at the two orbits, with a change of middle chart. -/
noncomputable section
namespace Examples.FormalCircle
open CategoryTheory SquareKit SmoothPresentationSite SmoothGeometricKL Orbifolds
open Orbifolds.FormalCircle ChartAction

abbrev base := free 0
abbrev stage := dual base

def hidden (a : ℝ) := (rotations base).symm (unit _,real.symm a)

theorem invisible :
    hidden 0 ≠ hidden 1 ∧ ∀ k : SmoothAlgebra.Hom (Carrier stage) ℝ,
      map k.toAlgHom.toRingHom (hidden 0) = map k.toAlgHom.toRingHom (hidden 1) := by
  constructor
  · intro h
    exact zero_ne_one (real.symm.injective (congrArg Prod.snd ((rotations base).symm.injective h)))
  · apply same_real_points base
    simp only [hidden,Equiv.apply_symm_apply]

def spin (a : ℝ) := atPoint.labels.symm (1,Multiplicative.ofAdd a)
def point (z v : ℂ) := atPoint.points.symm (z,v)

theorem recover (a : ℝ) (z v : ℂ) :
    atPoint.points (act (spin a) (point z v)) = (z,OrbitCore.target 1 a z v) := by
  refine (atPoint.target _ _).trans ?_
  rw [spin,point,MulEquiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact Prod.ext (by change (↑(1 : Circle) : ℂ)*z = z; simp) rfl

theorem fixed (a : ℝ) : act (spin a) (point 0 0) = point 0 0 := by
  apply atPoint.points.injective
  rw [recover,point,Equiv.apply_symm_apply]
  simp [OrbitCore.target,OrbitCore.apply_anchor]

theorem speeds : Function.Injective spin := fun _ _ h =>
  congrArg (fun x : OrbitCore.Speed => x.2.toAdd) (atPoint.labels.symm.injective h)

theorem free (a : ℝ) :
    OrbitCore.cls 1 (atPoint.points (act (spin a) (point 1 1))).2 = OrbitCore.cls 1 1 ∧
      OrbitCore.cls 1 1 ≠ 0 := by
  rw [recover]
  exact ⟨Examples.OrbitCore.transverse a,Examples.OrbitCore.survives⟩

def passage (i j : Bool) (a : ℝ) : classicalTangent.Arrows i j :=
  ⟨((1,Multiplicative.ofAdd a),(0,0)),by
    change Inside i (0 : ℂ).re ∧ Inside j ((↑(1 : Circle) : ℂ)*0).re
    cases i <;> cases j <;> norm_num [Inside]⟩

def overlap (j : Bool) (a b : ℝ) : classicalTangent.Matching false j true :=
  ⟨(passage false j a,passage j true b),by
    change ((↑(1 : Circle) : ℂ)*0,OrbitCore.target 1 a 0 0) = (0,0)
    simp [OrbitCore.target,OrbitCore.apply_anchor]⟩

def lift (j : Bool) (a b : ℝ) := (atPoint.pullback false j true).symm (overlap j a b)

theorem move (a b c : ℝ) : Rel (lift false a b) (lift true (a+c) (b-c)) := by
  rw [atPoint.change_middle,lift,lift,Equiv.apply_symm_apply,Equiv.apply_symm_apply,← balanced]
  refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
  apply Multiplicative.toAdd.injective
  change b+a = (b-c)+(a+c)
  ring


def speedLine : {g : Rot (Carrier stage) // (atPoint.labels g).1 = 1} ≃ ℝ where
  toFun g := (atPoint.labels g.val).2.toAdd
  invFun a := ⟨spin a,by rw [spin,MulEquiv.apply_symm_apply]⟩
  left_inv g := by
    apply Subtype.ext
    apply atPoint.labels.injective
    change atPoint.labels (spin _) = _
    rw [spin,MulEquiv.apply_symm_apply]
    exact Prod.ext g.property.symm rfl
  right_inv a := by
    change (atPoint.labels (spin a)).2.toAdd = a
    rw [spin,MulEquiv.apply_symm_apply]
    rfl

theorem speedLine_fixed (g : {g : Rot (Carrier stage) // (atPoint.labels g).1 = 1}) :
    act g.val (point 0 0) = point 0 0 := by
  have h : spin (speedLine g) = g.val := congrArg Subtype.val (speedLine.symm_apply_apply g)
  exact h ▸ fixed (speedLine g)

theorem agrees (g : Rot (Carrier stage)) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => ((atPoint.labels g).1 : ℂ) *
      (Circle.exp (t*(atPoint.labels g).2.toAdd) : ℂ) * (z + t*v))
      (atPoint.points (act g (point z v))).2 0 := by
  have e := atPoint.target g (point z v)
  rw [point,Equiv.apply_symm_apply] at e
  exact (show _ = _ from congrArg Prod.snd e).symm ▸
    OrbitCore.differentiated (atPoint.labels g).1 (atPoint.labels g).2.toAdd z v

abbrev formal := ordinaryCharts stage
def readSpeed (p : classicalTangent.Factors false true) :=
  (classicalTangent.join false p.1 true p.2).val.1.2.toAdd

def readJet (p : formal.Factors false true) :=
  (atPoint.labels (formal.join false p.1 true p.2).val.1).2.toAdd

theorem readSpeed_eq_of_rel (p q : classicalTangent.Factors false true) (h : Rel p.2 q.2) :
    readSpeed p = readSpeed q := congrArg (fun f => f.val.1.2.toAdd) ((balanced _ _).mpr h)

theorem readJet_eq_of_rel (p q : formal.Factors false true) (h : Rel p.2 q.2) :
    readJet p = readJet q := by
  unfold readJet
  rw [(balanced _ _).mpr h]

theorem descended :
    (descend readJet readJet_eq_of_rel).exists.choose =
      (descend readSpeed readSpeed_eq_of_rel).exists.choose ∘ atPoint.arrow false true :=
  atPoint.after_descent readJet readSpeed readJet_eq_of_rel readSpeed_eq_of_rel fun p =>
    congrArg (fun f => f.val.1.2.toAdd) (atPoint.product p.2)

theorem normal {z : ℂ} (hz : z ≠ 0) (a : ℝ) (v : ℂ) :
    OrbitCore.freeNormal hz (OrbitCore.cls z (atPoint.points (act (spin a) (point z v))).2) =
      OrbitCore.freeNormal hz (OrbitCore.cls z v) := by
  rw [recover]
  apply congrArg (OrbitCore.freeNormal hz)
  have h := OrbitCore.forget_speed 1 a z v
  rw [OrbitCore.transport_cls,Circle.coe_one,one_mul,one_mul] at h
  exact h

theorem square_control :
    HasDerivAt (fun t : ℝ => t*t) 0 0 ∧
    ¬ ∃ f : ℝ → ℝ, (∀ t, f t * f t = 0) ∧ HasDerivAt f 1 0 :=
  Examples.OrbitCore.square_fibre

/-- At a parameter stage already containing a nilpotent, compare both
legs and the full target of the first leg, including velocity. -/
theorem twice (p : (ordinaryCharts (dual stage)).Matching false true false) :
    let e := extend stage
    let q := e.pullback false true false p
    q.val.1 = e.arrow false true p.val.1 ∧
    q.val.2 = e.arrow true false p.val.2 ∧
    (tangentCharts stage).act q.val.1.val.1 q.val.1.val.2 = e.points p.val.2.val.2 :=
  ⟨(extend stage).first p,(extend stage).second p,(extend stage).middle p⟩

end Examples.FormalCircle
