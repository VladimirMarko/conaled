import Applications.AD.Secant
import Mathlib.CategoryTheory.Action

/-! Scaled finite updates as action groupoids. -/
noncomputable section
set_option autoImplicit false
namespace Applications.AD.Edit
open CategoryTheory Incremental
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s t : ℝ}

@[ext] structure Point (E : Type) (t : ℝ) where
  val : E

instance : MulAction (Multiplicative E) (Point E t) where
  smul u x := ⟨x.val + t • u.toAdd⟩
  one_smul x := Point.ext (by change x.val + t • (0:E) = _; simp)
  mul_smul u v x := Point.ext (by
    change x.val + t • (u.toAdd + v.toAdd) = x.val + t • v.toAdd + t • u.toAdd
    rw [add_comm u.toAdd, smul_add, add_assoc])

abbrev Space (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) :=
  ActionCategory (Multiplicative E) (Point E t)

def point (t : ℝ) (x : E) : Space E t := (⟨x⟩ : Point E t)

def base (x : Space E t) : E := x.back.val

def delta {x y : Space E t} (f : x ⟶ y) : E :=
  Multiplicative.toAdd (show Multiplicative E from f.hom)

theorem endpoint {x y : Space E t} (f : x ⟶ y) : base x + t • delta f = base y :=
  congrArg Point.val f.map_val

def arrow {x y : Space E t} (u : E) (h : base x + t • u = base y) : x ⟶ y :=
  Functor.Elements.homMk (Multiplicative.ofAdd u) (Point.ext h)

theorem delta_ext {x y : Space E t} {f g : x ⟶ y} (h : delta f = delta g) : f = g := by
  exact Functor.Elements.hom_ext h

theorem delta_comp {x y z : Space E t} (f : x ⟶ y) (g : y ⟶ z) :
    delta (f ≫ g) = delta f + delta g := add_comm _ _

/-- At nonzero scale there is exactly one arrow per pair of endpoints. -/
def pair (ht : t ≠ 0) (x y : Space E t) : (x ⟶ y) ≃ Unit where
  toFun _ := ()
  invFun _ := arrow (t⁻¹ • (base y - base x)) (by rw [smul_inv_smul₀ ht, add_sub_cancel])
  left_inv f := by
    apply delta_ext
    apply scaled_injective ht (base x)
    exact (endpoint _).trans (endpoint f).symm
  right_inv _ := rfl

theorem stationary {x y : Space E 0} (f : x ⟶ y) : x = y := by
  have h := endpoint f
  rw [zero_smul, add_zero] at h
  exact (ActionCategory.objEquiv _ _).symm.injective (Point.ext h)

/-- At zero all directions survive as loops. -/
def loops (x : Space E 0) : (x ⟶ x) ≃ E where
  toFun := delta
  invFun u := arrow u (by simp)
  left_inv _ := delta_ext rfl
  right_inv _ := rfl

theorem loops_comp (x : Space E 0) (f g : x ⟶ x) :
    loops x (f ≫ g) = loops x f + loops x g := delta_comp f g

def send (f : Incremental.Map (scaled E t) (scaled F s)) {x y : Space E t} (a : x ⟶ y) :
    point s (f.run (base x)) ⟶ point s (f.run (base y)) :=
  arrow (f.change (base x) (delta a))
    ((f.correct _ _).trans (congrArg f.run (endpoint a)))

/-- Preserving the label, including on loops, is essential at zero scale. -/
theorem regular_iff (f : Incremental.Map (scaled E t) (scaled F s)) :
    f.Regular ↔
      (∀ x : Space E t, send f (𝟙 x) = 𝟙 _) ∧
      (∀ {x y z : Space E t} (a : x ⟶ y) (b : y ⟶ z),
        send f (a ≫ b) = send f a ≫ send f b) := by
  constructor
  · intro h
    refine ⟨fun x => delta_ext (h.zero (base x)), ?_⟩
    intro x y z a b
    apply delta_ext
    rw [delta_comp (send f a)]
    change f.change (base x) (delta (a ≫ b)) = f.change (base x) (delta a) + f.change (base y) (delta b)
    rw [delta_comp, h.add]
    exact congrArg (fun v => f.change (base x) (delta a) + f.change v (delta b)) (endpoint a)
  · rintro ⟨hi,hc⟩
    refine ⟨fun x => congrArg delta (hi (point t x)), ?_⟩
    intro x u v
    let a : point t x ⟶ point t (x + t • u) := arrow u rfl
    let b : point t (x + t • u) ⟶ point t (x + t • u + t • v) := arrow v rfl
    have h := congrArg delta (hc a b)
    rw [delta_comp (send f a)] at h
    change f.change x (delta (a ≫ b)) = _ at h
    rw [delta_comp] at h
    exact h

def transport (f : Incremental.Map (scaled E t) (scaled F s)) (h : f.Regular) :
    Space E t ⥤ Space F s where
  obj x := point s (f.run (base x))
  map := send f
  map_id := ((regular_iff f).mp h).1
  map_comp := ((regular_iff f).mp h).2

def action (t : ℝ) (f : DMap E F) : Space E t ⥤ Space F t :=
  transport (f.secant t) (f.secant_regular t)

theorem transport_congr {f g : Incremental.Map (scaled E t) (scaled F s)}
    (h : f = g) (hf : f.Regular) (hg : g.Regular) : transport f hf = transport g hg := by
  subst g; rfl

theorem action_comp (g : DMap F G) (f : DMap E F) (t : ℝ) :
    action t (g.comp f) = action t f ⋙ action t g := by
  exact transport_congr (g.secant_comp f t) _ ((g.secant_regular t).comp (f.secant_regular t))

def rescale (s t : ℝ) : Incremental.Map (scaled E (s*t)) (scaled E t) where
  run := id
  change _ u := s • u
  correct x u := by simp [scaled, smul_smul, mul_comm]

theorem rescale_regular (s t : ℝ) :
    (rescale (E := E) s t).Regular := by
  constructor <;> intros <;> simp [rescale, scaled, smul_add]

theorem scale (f : DMap E F) (s t : ℝ) (x u : E) :
    (f.secant t).change x (s • u) = s • (f.secant (s*t)).change x u := by
  by_cases ht : t = 0
  · simp [DMap.secant, ht]
  by_cases hs : s = 0
  · simp [DMap.secant, hs, ht]
  simp [DMap.secant, hs, ht, smul_smul, mul_comm t s, mul_inv_rev,
    mul_left_comm s t⁻¹]

def changeScale (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (s t : ℝ) :
    Space E (s*t) ⥤ Space E t := transport (rescale s t) (rescale_regular s t)

theorem natural (f : DMap E F) (s t : ℝ) :
    changeScale E s t ⋙ action t f = action (s*t) f ⋙ changeScale F s t := by
  have h : Incremental.comp (f.secant t) (rescale s t) =
      Incremental.comp (rescale s t) (f.secant (s*t)) :=
    Incremental.Map.ext (fun _ => rfl) (scale f s t)
  change transport _ ((f.secant_regular t).comp (rescale_regular s t)) =
    transport _ ((rescale_regular s t).comp (f.secant_regular (s*t)))
  exact transport_congr h _ _

theorem delta_inv {x y : Space E t} (a : x ⟶ y) : delta (inv a) = -delta a := by
  apply neg_eq_of_add_eq_zero_right
    (show delta a + delta (inv a) = 0 by rw [← delta_comp, IsIso.hom_inv_id]; rfl) |>.symm

theorem action_id (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (t : ℝ) :
    action t (DMap.ident (E := E)) = 𝟭 (Space E t) := by
  have h : (DMap.ident (E := E)).secant t = Incremental.ident (scaled E t) := by
    refine Incremental.Map.ext (fun _ => rfl) (fun x u => ?_)
    exact DMap.secant_linear (ContinuousLinearMap.id ℝ E) t x u
  exact transport_congr h (DMap.secant_regular _ _) ⟨fun _ => rfl,fun _ _ _ => rfl⟩

end Applications.AD.Edit
