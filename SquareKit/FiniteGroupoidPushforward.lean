import SquareKit.FiniteGroupoidIntegral
import Mathlib.Tactic.Ring

/-! Finite homotopy pullbacks and integration along functors. -/
noncomputable section
namespace SquareKit.GroupoidIntegral
open CategoryTheory
variable {G H K : Type*} [Groupoid G] [Groupoid H] [Groupoid K]

/-- The connectors in a comma category of groupoids are already invertible. -/
instance commaGroupoid (F : G ⥤ H) (J : K ⥤ H) : Groupoid (Comma F J) :=
  Groupoid.ofIsIso fun f => by
    let e := Comma.isoMk (asIso f.left) (asIso f.right) f.w
    exact (inferInstance : IsIso e.hom)

attribute [local instance] EssentiallyFinite.components finite_hom
local instance classEnum [EssentiallyFinite G] : Fintype (Classes G) := Fintype.ofFinite _
variable [EssentiallyFinite G] [EssentiallyFinite H] [EssentiallyFinite K]
open Classical

def kernel (c : Classes G) := arrows c.out

omit [EssentiallyFinite G] in
theorem kernel_cl (x : G) : kernel (cl x) = arrows x := by
  funext d
  rw [kernel, arrows_eq, arrows_eq x, show cl (cl x).out = cl x from Quotient.out_eq _]

omit [EssentiallyFinite G] in
theorem kernel_eq (c d : Classes G) : kernel c d = if c = d then order d else 0 := by
  rw [kernel, arrows_eq, show cl c.out = c from Quotient.out_eq _]

/-- A class contributes once for each connector to the target object. -/
def push (F : G ⥤ H) (w : Weight G) : Weight H :=
  fun d => integral fun c => kernel (classes F c) d * w c

theorem pairing (F : G ⥤ H) (w : Weight G) (v : Weight H) :
    integral (fun d => push F w d * v d) = integral (fun c => w c * v (classes F c)) := by
  simp only [push, integral, Finset.sum_mul, div_eq_mul_inv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_eq_single (classes F c)]
  · rw [kernel_eq, ite_eq_left rfl]
    have h := (order_pos (classes F c)).ne'
    field_simp
  · intro d _ h
    simp [kernel_eq, Ne.symm h]
  · simp

theorem fubini (F : G ⥤ H) (w : Weight G) : integral (push F w) = integral w := by
  simpa using pairing F w (fun _ => 1)

omit [EssentiallyFinite K] in
theorem push_comp (F : G ⥤ H) (J : H ⥤ K) (w : Weight G) :
    push (F ⋙ J) w = push J (push F w) := by
  funext d
  symm
  change integral (fun c => kernel (classes J c) d * push F w c) = _
  simp_rw [mul_comm _ (push F w _)]
  rw [pairing F w (fun c => kernel (classes J c) d)]
  unfold push
  congr 1
  funext c
  induction c using Quotient.inductionOn with
  | _ x => exact mul_comm _ _

omit [EssentiallyFinite H] in
theorem projection_formula (F : G ⥤ H) (w : Weight G) (v : Weight H) :
    push F (fun c => w c * v (classes F c)) = fun d => push F w d * v d := by
  funext d
  simp only [push, integral, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : classes F c = d
  · rw [h, ← mul_assoc, div_mul_eq_mul_div]
  · simp [kernel_eq, h]

section Pullback
variable (F : G ⥤ H) (J : K ⥤ H)

private def point (x : G) (y : K) (a : F.obj x ⟶ J.obj y) : Comma F J := ⟨x,y,a⟩

/-- Given the two sides of a square into a fixed target, the source
connector is uniquely determined by commutativity. -/
private def incoming (x : G) (y : K) (z : Comma F J) :
    (Σ a : F.obj x ⟶ J.obj y, point F J x y a ⟶ z) ≃
      ((x ⟶ z.left) × (y ⟶ z.right)) where
  toFun p := (p.2.left, p.2.right)
  invFun p := ⟨F.map p.1 ≫ z.hom ≫ inv (J.map p.2), ⟨p.1,p.2,by simp [point]⟩⟩
  left_inv := by
    rintro ⟨a, ⟨l,r,h⟩⟩
    change x ⟶ z.left at l
    change y ⟶ z.right at r
    change F.map l ≫ z.hom = a ≫ J.map r at h
    have ha : F.map l ≫ z.hom ≫ inv (J.map r) = a := by rw [← Category.assoc, h]; simp
    subst a
    rfl
  right_inv _ := rfl

instance : EssentiallyFinite (Comma F J) := by
  let P := Σ c : Classes G, Σ d : Classes K, F.obj c.out ⟶ J.obj d.out
  let a : P → Comma F J := fun p => point F J p.1.out p.2.1.out p.2.2
  apply finite_of_cover a
  · intro z
    obtain ⟨l⟩ := cl_eq.mp (show cl (cl z.left).out = cl z.left from Quotient.out_eq _)
    obtain ⟨r⟩ := cl_eq.mp (show cl (cl z.right).out = cl z.right from Quotient.out_eq _)
    let q := (incoming F J _ _ z).symm (l,r)
    exact ⟨⟨cl z.left, cl z.right, q.1⟩, ⟨q.2⟩⟩
  · intro z
    exact Finite.of_injective (fun f : z ⟶ z => (f.left, f.right))
      fun _ _ h => CommaMorphism.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

private theorem arrow_count (x : G) (y : K) (z : Comma F J)
    [Fintype (F.obj x ⟶ J.obj y)] :
    (∑ a : F.obj x ⟶ J.obj y, (Nat.card (point F J x y a ⟶ z) : ℚ)) =
      arrows x (cl z.left) * arrows y (cl z.right) := by
  rw [← Nat.cast_sum, ← Nat.card_sigma, Nat.card_congr (incoming F J x y z),
    Nat.card_prod, Nat.cast_mul]
  rfl

private theorem evaluate_kernel (w : Weight G) (c : Classes G) :
    (∑ i : Classes G, kernel i c * (w i / order i)) = w c := by
  rw [Finset.sum_eq_single c]
  · rw [kernel_eq, ite_eq_left rfl, mul_div_cancel₀ _ (order_pos c).ne']
  · intro i _ h
    simp [kernel_eq, h]
  · simp

/-- Integrate a product of weights on the two legs of the homotopy pullback.
For each pair of representatives all connectors contribute separately. -/
theorem comma_integral (w : Weight G) (v : Weight K) :
    integral (fun c => w (classes (Comma.fst F J) c) * v (classes (Comma.snd F J) c)) =
      integral (fun d => push F w (classes J d) * v d) := by
  let _ := fun (c : Classes G) (d : Classes K) =>
    Fintype.ofFinite (F.obj c.out ⟶ J.obj d.out)
  let P := Σ c : Classes G, Σ d : Classes K, F.obj c.out ⟶ J.obj d.out
  let a : P → Comma F J := fun p => point F J p.1.out p.2.1.out p.2.2
  let b : P → ℚ := fun p => w p.1 / order p.1 * (v p.2.1 / order p.2.1)
  have ha := presentation a (fun c => w (classes (Comma.fst F J) c) *
      v (classes (Comma.snd F J) c)) b
  refine (ha ?_).trans ?_
  · intro z
    change _ = w (cl z.left) * v (cl z.right)
    rw [← evaluate_kernel w (cl z.left), ← evaluate_kernel v (cl z.right),
      Fintype.sum_sigma, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_sigma, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    change (∑ i : F.obj c.out ⟶ J.obj d.out,
      (Nat.card (point F J c.out d.out i ⟶ z) : ℚ) * (w c / order c * (v d / order d))) = _
    rw [← Finset.sum_mul, arrow_count]
    unfold kernel
    ring
  · rw [Fintype.sum_sigma]
    simp only [Fintype.sum_sigma, b, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rw [Finset.sum_comm]
    unfold push integral
    apply Finset.sum_congr rfl
    intro d _
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    have hk : kernel (classes F c) (classes J d) =
        (Nat.card (F.obj c.out ⟶ J.obj d.out) : ℚ) := by
      have eq (c : Classes G) : classes F c = cl (F.obj c.out) :=
        congrArg (classes F) c.out_eq.symm
      rw [eq, show classes J d = cl (J.obj d.out) from congrArg (classes J) d.out_eq.symm, kernel_cl]
      rfl
    rw [hk]
    ring

theorem base_change (w : Weight G) :
    push (Comma.snd F J) (w ∘ classes (Comma.fst F J)) = push F w ∘ classes J := by
  funext d
  change integral (fun c => kernel (classes (Comma.snd F J) c) d * w (classes (Comma.fst F J) c)) = _
  simp_rw [mul_comm (kernel _ d)]
  rw [comma_integral F J w (fun i => kernel i d)]
  unfold integral
  simp_rw [mul_comm _ (kernel _ d), mul_div_assoc]
  exact evaluate_kernel (push F w ∘ classes J) d

end Pullback
instance (M : Type*) [Group M] [Finite M] : EssentiallyFinite (SingleObj M) :=
  finite_of_cover (fun _ : Unit => SingleObj.star M)
    (fun _ => ⟨(), ⟨(1 : M)⟩⟩) (fun _ => (inferInstance : Finite M))

theorem single_integral (M : Type*) [Group M] [Finite M] (w : Weight (SingleObj M)) :
    integral w = w (cl (SingleObj.star M)) / Nat.card M := by
  refine (presentation (fun _ : Unit => SingleObj.star M) w
    (fun _ => w (cl (SingleObj.star M)) / Nat.card M) ?_).trans (by simp)
  intro y
  have h : y = SingleObj.star M := Subsingleton.elim _ _
  subst y
  rw [Fintype.sum_unique]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.card_pos (α := M)).ne')

abbrev Point := SingleObj Unit

def atPoint (y : H) : Point ⥤ H := (Functor.const Point).obj y

/-- Objects consist of a source object, the unique point, and an invertible
arrow from its image to y. Morphisms satisfy the comma square. -/
abbrev Fiber (F : G ⥤ H) (y : H) := Comma F (atPoint y)

theorem push_fiber (F : G ⥤ H) (w : Weight G) (y : H) :
    push F w (cl y) = integral (w ∘ classes (Comma.fst F (atPoint y))) := by
  have h := comma_integral F (atPoint y) w (fun _ => 1)
  rw [single_integral] at h
  simpa only [mul_one, Nat.card_eq_fintype_card, Fintype.card_unit, Nat.cast_one, div_one] using! h.symm

end SquareKit.GroupoidIntegral
