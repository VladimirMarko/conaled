import Applications.AD.Secant
import Applications.Incremental.Arithmetic
import Mathlib.Tactic.NormNum

/-! Compare finite and tangent observations and test the vertical second derivative. -/
noncomputable section
namespace Examples.ScaledChange
open Applications.AD Incremental

def times : DMap (ℝ × ℝ) ℝ := DMap.fst.mul DMap.snd
def sq : DMap ℝ ℝ := DMap.ident.mul DMap.ident

theorem times_change (t x y u v : ℝ) :
    (times.secant t).change (x,y) (u,v) = x*v + y*u + t*u*v := by
  rw [times, DMap.secant_mul, DMap.fst, DMap.snd, DMap.secant_linear, DMap.secant_linear]
  rfl

theorem times_one (p d : ℝ × ℝ) :
    (times.secant 1).change p d = (mulMap ℝ).change p d := by
  rw [times_change]
  simp [mulMap, mul_comm]

theorem times_zero (p d : ℝ × ℝ) :
    (times.secant 0).change p d = (tangent times (p,d)).2 := by
  simp [DMap.secant, tangent]

theorem simultaneous :
    (times.secant 1).change (2,3) (1,2) = 9 ∧
    (tangent times ((2,3),(1,2))).2 = 7 := by
  rw [← times_zero, times_change, times_change]
  norm_num

theorem composite (t : ℝ) :
    ((sq.comp times).secant t).Regular ∧
    ((sq.comp times).secant t).change (2,3) (1,2) =
      (sq.secant t).change 6 (7 + 2*t) := by
  rw [DMap.secant_comp]
  refine ⟨(sq.secant_regular t).comp (times.secant_regular t), ?_⟩
  change (sq.secant t).change ((2:ℝ)*3) ((times.secant t).change (2,3) (1,2)) = _
  rw [times_change]
  congr 1 <;> ring

/-- A certified implementation emits the same net edit on a cancelling pair. -/
theorem cancel {r : Stateful.Ops (scaled (ℝ × ℝ) 1) (scaled ℝ 1)}
    {P : ℝ × ℝ → r.State → Prop} (h : Stateful.Laws times.primal r P) (x d : ℝ × ℝ) :
    r.emissions (r.init x) [d,-d] = 0 := by
  rw [(times.secant_regular 1).emissions (scaled_injective one_ne_zero) h x _ (h.init x)]
  simpa [scaled] using (times.secant_regular 1).zero x

/-- Two histories from zero agree at the observation and differ after a common edit. -/
theorem histories :
    let r := Stateful.ofMap (mulMap ℤ)
    let a := r.replay (r.init (0,0)) [(1,0)]
    let b := r.replay (r.init (0,0)) [(2,0)]
    r.observe a = r.observe b ∧ a ≠ b ∧
      r.observe (r.repair a (0,1)).1 ≠ r.observe (r.repair b (0,1)).1 := by
  change (1:ℤ)*0 = 2*0 ∧ ((1,0) : ℤ × ℤ) ≠ (2,0) ∧ (1:ℤ)*1 ≠ 2*1
  decide

/-- The first difference of square, itself represented by a certified map. -/
def first (t : ℝ) : DMap (ℝ × ℝ) ℝ :=
  (times.scale 2).add ((DMap.snd.mul DMap.snd).scale t)

theorem first_correct (t x u : ℝ) :
    (first t).primal (x,u) = (sq.secant t).change x u := by
  rw [sq, DMap.secant_mul]
  have idc : (DMap.ident.secant t).change x u = u :=
    DMap.secant_linear (ContinuousLinearMap.id ℝ ℝ) t x u
  rw [idc]
  change 2 * (x*u) + t*(u*u) = x*u + x*u + t*u*u
  ring

/-- C∂.6 on square for every base, direction and vertical increment. -/
theorem vertical_iff (t : ℝ) :
    (∀ x u v : ℝ, ((first t).secant t).change (x,u) (0,v) =
      (sq.secant t).change (x + t*u) v) ↔ t = 0 ∨ t = 1 := by
  have calcEq (x u v : ℝ) :
      ((first t).secant t).change (x,u) (0,v) =
        (sq.secant t).change (x + t*u) v + t*(t-1)*v^2 := by
    rw [← first_correct, first, DMap.secant_add, DMap.secant_scale, DMap.secant_scale,
      times_change, DMap.secant_mul, DMap.snd, DMap.secant_linear]
    change 2*(x*v + u*0 + t*0*v) + t*(u*v + u*v + t*v*v) =
      2*((x+t*u)*v) + t*(v*v) + t*(t-1)*v^2
    ring
  simp_rw [calcEq, add_eq_left]
  constructor
  · intro h
    simpa [mul_eq_zero, sub_eq_zero] using h 0 0 1
  · rintro (rfl | rfl) <;> simp

/-- Replay the composite backend through states and compare its actual emission
with the exact finite product followed by the exact finite square. -/
theorem repair (x d : ℝ × ℝ) :
    let r := Stateful.comp (Stateful.ofMap (sq.secant 1)) (Stateful.ofMap (times.secant 1))
    r.emissions (r.init x) [d] =
      (squareMap ℝ).change (x.1*x.2) ((mulMap ℝ).change x d) ∧
    r.observe (r.replay (r.init x) [d]) = (sq.comp times).primal (x + d) := by
  have h := (Stateful.ofMap_laws (times.secant 1)).comp (Stateful.ofMap_laws (sq.secant 1))
  constructor
  · rw [((sq.secant_regular 1).comp (times.secant_regular 1)).emissions
        (scaled_injective one_ne_zero) h x _ (h.init x), List.sum_singleton]
    change (sq.secant 1).change (x.1*x.2) ((times.secant 1).change x d) = _
    rw [times_one, ← first_correct]
    simp [first, DMap.add, DMap.scale, times, DMap.mul, DMap.snd, DMap.fst, DMap.linear,
      squareMap, additive]
    ring
  · exact (h.replay x _ (h.init x) [d]).trans
      (congrArg (sq.comp times).primal (by simp [scaled]))

/-- Exact updates at scale zero can emit even a non-regular constant. -/
def bad : Incremental.Map (scaled ℝ 0) (scaled ℝ 0) where
  run := id
  change _ _ := 1
  correct _ _ := by simp [scaled]

example : ¬ bad.Regular := fun h => one_ne_zero (h.zero 0)

/-- Even regularity cannot select the tangent at zero scale. -/
def silent : Incremental.Map (scaled ℝ 0) (scaled ℝ 0) where
  run := id
  change _ _ := 0
  correct _ _ := by simp [scaled]

example : silent.Regular ∧ silent.change 0 1 ≠ (DMap.ident.secant 0).change (0:ℝ) 1 := by
  exact ⟨⟨fun _ => rfl, fun _ _ _ => (zero_add _).symm⟩, by simp [silent, DMap.secant, DMap.ident]⟩

/-- At zero the update equation has lost all information, yet the limiting rule
recovers the product tangent from any family of exact scaled repairs. -/
theorem recover (d : ℝ → (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (update : ∀ t x u, times.primal x + t • d t x u = times.primal (x + t • u))
    (limit : ∀ x u, Filter.Tendsto (fun t => d t x u)
      (nhdsWithin 0 {0}ᶜ) (nhds (d 0 x u))) (x u : ℝ × ℝ) :
    d 0 x u = (tangent times (x,u)).2 :=
  (times.secant_unique d update limit 0 x u).trans (times_zero x u)

end Examples.ScaledChange
