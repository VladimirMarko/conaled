import SquareKit.FiniteGroupoidPushforward
import Applications.Orbifolds.QuarterTurn
import Mathlib.CategoryTheory.Groupoid.Discrete

/-! Counting the ineffective quarter-turn isotropy retained in
`Examples.SmoothNativeBibundleGlobal`, at one object. -/
noncomputable section
namespace Examples.GroupoidCardinality
open CategoryTheory SquareKit.GroupoidIntegral Orbifolds.QuarterTurn

theorem point : integral (fun _ : Classes Point => 1) = 1 := by
  rw [single_integral]
  simp

theorem ineffective : integral (fun _ : Classes (SingleObj C4) => 1) = 1/4 := by
  rw [single_integral, card_C4]
  norm_num

/-- The two orbit sets are singletons, yet their integrals differ. -/
theorem orbit_loss :
    Nonempty (Classes (SingleObj C4) ≃ Classes Point) ∧
      integral (fun _ : Classes (SingleObj C4) => 1) ≠ integral (fun _ : Classes Point => 1) := by
  refine ⟨⟨⟨fun _ => cl (SingleObj.star Unit), fun _ => cl (SingleObj.star C4),
    fun c => ?_, fun c => ?_⟩⟩, by rw [point, ineffective]; norm_num⟩
  all_goals
    induction c using Quotient.inductionOn with
    | _ x => exact congrArg cl (Subsingleton.elim _ x)

instance : EssentiallyFinite (Discrete Empty) :=
  finite_of_cover (G := Discrete Empty) id (fun x => ⟨x, ⟨𝟙 x⟩⟩) fun _ => inferInstance

example (w : Weight (Discrete Empty)) : integral w = 0 := by
  let _ : IsEmpty (Classes (Discrete Empty)) :=
    ⟨fun c => nomatch c.out.as⟩
  simp [integral]

variable (M : Type*) [Group M]

/-- The left regular action is free and transitive. -/
theorem regular [Fintype M] : integral (fun _ : Classes (ActionCategory M M) => 1) = 1 := by
  rw [action_integral]
  simp [Nat.card_eq_fintype_card, Fintype.card_ne_zero]

abbrev inclusion := atPoint (SingleObj.star M)
abbrev InclusionFiber := Fiber (inclusion M) (SingleObj.star M)

/-- Each object records its comparison arrow. -/
def labels : InclusionFiber M ≃ M where
  toFun x := x.hom
  invFun g := ⟨SingleObj.star Unit, SingleObj.star Unit, g⟩
  left_inv := by
    rintro ⟨x,y,g⟩
    obtain rfl : x = SingleObj.star Unit := Subsingleton.elim _ _
    obtain rfl : y = SingleObj.star Unit := Subsingleton.elim _ _
    rfl
  right_inv _ := rfl

theorem discrete (x y : InclusionFiber M) : Nonempty (x ⟶ y) ↔ labels M x = labels M y := by
  constructor
  · rintro ⟨f⟩
    have h := f.w
    change 𝟙 _ ≫ y.hom = x.hom ≫ 𝟙 _ at h
    rw [Category.id_comp, Category.comp_id] at h
    exact h.symm
  · intro h
    obtain rfl := (labels M).injective h
    exact ⟨𝟙 _⟩

theorem thin (x y : InclusionFiber M) : Subsingleton (x ⟶ y) :=
  ⟨fun _ _ => CommaMorphism.ext (Subsingleton.elim (α := Unit) _ _)
    (Subsingleton.elim (α := Unit) _ _)⟩

variable [Finite M]

theorem mass : integral (fun _ : Classes (InclusionFiber M) => 1) = Nat.card M := by
  rw [show (fun _ : Classes (InclusionFiber M) => (1 : ℚ)) =
      (fun _ => 1) ∘ classes (Comma.fst (inclusion M) (inclusion M)) from rfl]
  rw [← push_fiber, push, single_integral]
  rw [show classes (inclusion M) (cl (SingleObj.star Unit)) = cl (SingleObj.star M) from rfl, kernel_cl]
  change (Nat.card M : ℚ) * 1 / Nat.card Unit = _
  simp

theorem cancellation :
    integral (push (inclusion M) (fun _ => 1)) = 1 := by
  rw [fubini]
  exact point

end Examples.GroupoidCardinality
