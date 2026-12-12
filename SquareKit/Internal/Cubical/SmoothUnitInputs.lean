import SquareKit.Internal.Cubical.SmoothReflectInverse
import SquareKit.Internal.Cubical.SmoothLocalExtension
import SquareKit.Internal.Cubical.SmoothPatchDiagonal
import SquareKit.Internal.Cubical.SmoothPatchProjection
import SquareKit.Internal.Cubical.SmoothPatchRebase

/-! On a canonical input, coherent lifts are exactly the original
family's own patch inputs, with the same sieve. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.PatchInput
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree
universe u
variable {A M W : Ordinary.{u}} (p : M ⟶ W) (q : A ⟶ M)
    {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ}

def push (x : PatchInput q X I) : PatchInput (q ≫ p) X I where
  sieve := x.sieve
  covers := x.covers
  base := atLabel p x.base
  data := x.data
  over := Patching.over_map (α := 𝟙 A) (τ := q ≫ p) (σ := p) rfl x.over

def pushMap : all q ⟶ all (q ≫ p) :=
  transformation (P := all q) (W := all (q ≫ p)) (push p q) (by
    intro X Y I J x f k
    erw [move_eq, move_eq]
    exact ext rfl (label_move p x.base f k).symm (by intros; rfl))

theorem unit_square :
    IsPullback (pushMap p q) (retain q) (induced p q) (Covered.unitMap p) := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  constructor
  · ext x
    refine PatchInput.ext rfl rfl ?_
    intro J k Y Z f hf hg c hc
    exact x.over k f hf c hc
  constructor
  · rintro ⟨S, hs, w, d, hd⟩ ⟨T, ht, v, g, hg⟩ ⟨u, h⟩
    obtain ⟨rfl, rfl⟩ := Covered.mk.inj h
    have j : d = g := eq_of_heq (PatchInput.mk.inj u).2.2
    subst g
    rfl
  · intro x a h
    refine ⟨rebase x a h, ?_, Covered.ext (congrArg PatchInput.sieve h) rfl⟩
    exact ext rfl (congrArg PatchInput.base h).symm (by intros; rfl)

variable {q} (R : Patching (Projection.ofMap q))

theorem retain_lawful {F : Composition q} (hF : F.Lawful) :
    (Composition.pull (compose_lawful (𝟙 M) hF) (unit_square (𝟙 M) q)).Lawful :=
  Composition.pull_lawful _ _

theorem retract_input {F : Composition q} (hF : F.Lawful) :
    ∃ K : Line (all q) (all q), K.Above (retain q) (Line.const (retain q)) ∧
      K.atEnd false = PatchLine.patchedMap R ≫ Covered.unitMap q ∧ K.atEnd true = 𝟙 _ := by
  have h := Composition.homogeneous_lawful (retain_lawful hF)
  have w : (inverse R).Above (retain q) (Line.const (retain q)) := fun _ _ => rfl
  have a : ∀ b, (segment R b).Above (retain q) (Line.const (retain q)) := by intro b X I x r; rfl
  have e : (segment R true).atEnd true = PatchLine.patchedMap R ≫ Covered.unitMap q := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact adjustment_end R x
  rw [← e]
  exact PathAdjustment.advance h (a true) (adjustment R).middle
    (PathAdjustment.advance h (a false) (adjustment R).begin_at
      ⟨inverse R, w, rfl, inverse_one R⟩)

def unitInverse {F : Composition q} (hF : F.Lawful) :
    VerticalInverse (retain q) (Covered.postMap q) (PatchLine.patchedMap R) where
  over := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact Covered.ext rfl (R.patch_over _ _ _ x.over)
  inv := Covered.unitMap q
  inv_over := rfl
  left := (retract_input R hF).choose
  left_over := (retract_input R hF).choose_spec.1
  left_start := (retract_input R hF).choose_spec.2.1
  left_finish := (retract_input R hF).choose_spec.2.2
  right := {
    val x s := ⟨x.sieve, x.covers, R.inverse _ x.covers x.val s⟩
    natural x s f k := by
      erw [Covered.move_eq, Covered.move_eq]
      exact Covered.ext rfl (R.inverse_move _ x.covers x.val s f k) }
  right_over x r := Covered.ext rfl (R.inverse_over _ x.covers x.val r)
  right_start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact Covered.ext rfl (R.zero _ x.covers x.val)
  right_finish := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro x
    exact Covered.ext rfl (R.one _ x.covers x.val)

end SquareKit.Cubical.SmoothModes.PatchInput
