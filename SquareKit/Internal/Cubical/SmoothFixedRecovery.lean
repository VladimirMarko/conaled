import SquareKit.Internal.Cubical.SmoothDecodeEncode
import SquareKit.Internal.Cubical.SmoothFixedDecode

/-! Record both induction terms at the same decoder. The two composites
use the same transport and box-path computation in opposite orders. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Marked
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K L : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) {π : K ⟶ L} (E : AtType π (projection p q a) M.reflIndex)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (c : Extension (Flat.box p) (source q a))
    {b : δ K ⟶ M.boxPaths.total} (R : M.Branch E P s c b)

structure Recovery (U : Decoded M.point c) where
  branch : Flat.inner c ≫ U.decode = R.value
  leftBase : PathComposite c.display (delta M.reflIndex ≫ Flat.inner c ≫ c.display)
    (R.beta.post U.laws.inv) U.encodeRefl
  crisp : AtType.PathResult E (AtType.recover_along U.laws branch) (codeOps c) c.small leftBase.path
  left : U.laws.left.reindex (Flat.inner c) = crisp.line
  rightBase : PathComposite M.boxPaths.display
    (U.reflBox ≫ M.boxPaths.display) (U.encodeRefl.post U.decode) R.beta
  datum : δ K ⟶ (Recenter.recover_along (intro_over p M.point) U.laws).total
  read : (Recenter.recover_along (intro_over p M.point) U.laws).line datum = rightBase.path
  ordinary : Induction (Vertical.compose
    (Recenter.recover_along (intro_over p M.point) U.laws).section_right
    (Composition.pull_lawful (M.boxPaths.lawful (Flat.filled P.lawful)) (IsPullback.of_hasPullback _ _)))
    U.reflBox (M.boxPaths.display ≫ Flat.display p) datum
  right : U.laws.right = (Recenter.recover_along (intro_over p M.point) U.laws).line (ordinary.lift.atEnd true)

variable (h : b ≫ M.boxPaths.display = introMap p x)
    (r : M.boxPaths.line b = Line.const (introMap p x))

include h r in
theorem recover :
    ∃ U : Decoded M.point c, U.reflPath = M.reflPath ∧ U.reflBox = b ∧
      Nonempty (M.Recovery E P s c R U) := by
  obtain ⟨D, i, j, k, o, l, n⟩ := M.decode E P s c h r R
  obtain ⟨C, S, V, g, _, m⟩ := M.encode_box_path E P s c R D i j k
  obtain ⟨B⟩ := D.right_composite P R.beta o l
  have a : B.path.atEnd false = D.reflBox ≫ D.laws.inv ≫ D.decode := by
    rw [B.start, ← Category.assoc, ← D.encodeRefl_start]
    rfl
  obtain ⟨z, I, W, A, t, _, y⟩ := decode_encode (intro_over p M.point) D.laws D.base
    (Flat.filled P.lawful) B.path B.above a (B.finish.trans n)
  let Z : VerticalInverse c.display M.boxPaths.display D.decode := { D.laws with
    left := V.left
    left_over := V.left_over
    left_start := V.left_start.trans (congrArg (D.decode ≫ ·) g)
    left_finish := V.left_finish
    right := W.right
    right_over := W.right_over
    right_start := W.right_start.trans (congrArg (· ≫ D.decode) t)
    right_finish := W.right_finish }
  let U : Decoded M.point c := { D with laws := Z }
  exact ⟨U, i, j, ⟨⟨k, C, S, m, B, z, A, I, y⟩⟩⟩
end SquareKit.Cubical.SmoothModes.Crisp.Marked
