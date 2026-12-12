import SquareKit.Internal.Cubical.SmoothCrispRule
import SquareKit.Internal.Cubical.SmoothReadSquare

/-! Apply a generic crisp function on any cartesian presentation of its argument. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Presheaf Points StageFilling SectionSpace
universe u
variable {A B K L : Context.{u}} {D M : Ordinary.{u}}
    (p : A ⟶ K) (i : δ A ⟶ D) (q : M ⟶ D)

abbrev functions := display (delta p) i q
abbrev parameter := (functions p i q).app here

variable {p i q} {m : B ⟶ A} {r : B ⟶ L} {σ : L ⟶ K}
    (e : IsPullback m r p σ)
    (t : L ⟶ (space (delta p) i q).left.obj here)
    (h : t ≫ parameter p i q = σ)

include e in
theorem constant_square : IsPullback (delta m) (delta r) (delta p) (delta σ) :=
  IsPullback.of_forall_isPullback_app fun _ => e

include h in
theorem over : (delta t ≫ Flat.eval _) ≫ functions p i q = delta σ := by
  erw [Category.assoc, Flat.eval_over]
  exact congrArg delta h

def applyAt : δ B ⟶ M :=
  atSquare (constant_square e).flip (i := i) (q := q) _ (over t h)

theorem applyAt_over : applyAt e t h ≫ q = delta m ≫ i :=
  atSquare_over _ _ _

include e in
theorem applyAt_exists (z : δ B ⟶ M) (hz : z ≫ q = delta m ≫ i) :
    ∃ (x : L ⟶ (space (delta p) i q).left.obj here) (hx : x ≫ parameter p i q = σ),
      applyAt e x hx = z := by
  obtain ⟨y, hy, k⟩ := atSquare_exists (constant_square e).flip z hz
  refine ⟨y.app here, NatTrans.congr_app hy here, ?_⟩
  unfold applyAt
  refine Eq.trans ?_ k
  congr 1
  exact Flat.raw_eval y
end SquareKit.Cubical.SmoothModes.Crisp
