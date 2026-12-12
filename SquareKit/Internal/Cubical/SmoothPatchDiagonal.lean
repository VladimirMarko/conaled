import SquareKit.Internal.Cubical.SmoothPatchLine
import SquareKit.Internal.Cubical.SmoothFiberContraction

/-! Deform two patches through the diagonal of their inverse paths. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.PatchLine
open CategoryTheory Limits Opposite SmoothPresentationSite IndexedTree Box PathStart PatchInput
universe u
variable {X Y : Siteᵒᵖ} {I J : Cubeᵒᵖ} {M W : Ordinary.{u}} {p : M ⟶ W}
    (R S : Patching (Projection.ofMap p))

def shift (b : Bool) (j t : Chain.Weight I) := if b then Cube.join j t else j

theorem shift_move (b : Bool) (j t : Chain.Weight I) (k : I ⟶ J) :
    Cube.comp k.unop (shift b j t) = shift b (Cube.comp k.unop j) (Cube.comp k.unop t) := by
  cases b
  · rfl
  · exact Cube.comp_join _ _ _

def diagonal (b c : Bool) : Line (cylinder (Covered.all M)) M where
  val a j := S.inverse _ a.x.covers (R.inverse _ a.x.covers a.x.val (shift b j a.r)) (shift c j a.r)
  natural a j f k := by
    rw [S.inverse_move, R.inverse_move, shift_move, shift_move,
      Side.move_eq (φ := Extent.top (Covered.all M)) a f k]
    exact congrArg (fun x : Covered M _ _ => S.inverse _ x.covers
      (R.inverse _ x.covers x.val (shift b (Cube.comp k.unop j) (Cube.comp k.unop a.r)))
      (shift c (Cube.comp k.unop j) (Cube.comp k.unop a.r))) (Covered.move_eq a.x f k).symm

theorem diagonal_above (b c : Bool) :
    (diagonal R S b c).Above p (.const (forget _ ≫ Covered.projection p)) :=
  fun _ _ => (S.inverse_over _ _ _ _).trans (R.inverse_over _ _ _ _)

theorem diagonal_finish (b c : Bool) :
    (diagonal R S b c).atEnd true = forget _ ≫ Covered.forget M := by
  apply NatTrans.ext
  funext X
  apply NatTrans.ext
  funext I
  apply ConcreteCategory.hom_ext
  intro a
  change S.inverse _ a.x.covers (R.inverse _ a.x.covers a.x.val
    (shift b (Cube.endpoint _ true) a.r)) (shift c (Cube.endpoint _ true) a.r) = a.x.val
  simp only [shift, Cube.one_join, ite_self, S.one, R.one]

def entryLeg : PatchLine p where
  action := (PatchInput.inverse R).post (PatchInput.apply S)
  over x t := S.patch_over _ _ _ (mapInverse R x t).over
  witness := diagonal R S true false
  above := diagonal_above R S _ _
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro a
    change S.inverse _ a.x.covers (R.inverse _ a.x.covers a.x.val
      (Cube.join (Cube.endpoint _ false) a.r)) (Cube.endpoint _ false) =
      atLabel (PatchInput.apply S) (mapInverse R (Covered.unit p a.x) a.r)
    rw [SectionSpace.zero_join]
    refine Eq.trans ?_ (congrArg (atLabel (PatchInput.apply S)) (mapInverse_unit R a.x _)).symm
    exact S.zero _ _ _
  finish := diagonal_finish R S _ _

def spliceLeg (b : Bool) : PatchLine p where
  action := (segment R b).post (PatchInput.apply S)
  over x t := S.patch_over _ _ _ ((segment R b).val x t).over
  witness := diagonal R S false false
  above := diagonal_above R S _ _
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro a
    change _ = atLabel (PatchInput.apply S) ((segment R b).val (Covered.unit p a.x) a.r)
    have e : (segment R b).val (Covered.unit p a.x) a.r =
        mapInverse R (Covered.unit p a.x) (Cube.endpoint _ false) :=
      congrArg (fun K : Line (Covered.all M) (PatchInput.all p) => K.val a.x a.r) (segment_fixed R b)
    rw [e]
    refine Eq.trans ?_ (congrArg (atLabel (PatchInput.apply S)) (mapInverse_unit R a.x _)).symm
    exact S.zero _ _ _
  finish := diagonal_finish R S _ _

def patchedMap : PatchInput.all p ⟶ Covered.all M :=
  transformation (P := PatchInput.all p) (W := Covered.all M) (patched R) (by
    intro X Y I J x f k
    refine (Covered.move_eq _ _ _).trans ?_
    exact Covered.ext (congrArg PatchInput.sieve (PatchInput.move_eq x f k).symm)
      (label_move (PatchInput.apply R) x f k).symm)

def exitLeg : PatchLine p where
  action := (Covered.inverseLine (𝟙 M) S).reindex (patchedMap R)
  over x t := (S.inverse_over _ _ _ _).trans (R.patch_over _ _ _ x.over)
  witness := diagonal R S false true
  above := diagonal_above R S _ _
  start := by
    apply NatTrans.ext
    funext X
    apply NatTrans.ext
    funext I
    apply ConcreteCategory.hom_ext
    intro a
    change S.inverse _ a.x.covers (R.inverse _ a.x.covers a.x.val (Cube.endpoint _ false))
      (Cube.join (Cube.endpoint _ false) a.r) = _
    rw [SectionSpace.zero_join]
    exact congrArg (fun x => S.inverse _ a.x.covers x a.r) (R.zero _ _ _)
  finish := diagonal_finish R S _ _

theorem entry_end : (entryLeg R S).atEnd true = S := by
  apply Patching.ext
  · intro X I U h w d hd
    let x : PatchInput p X I := ⟨U, h, w, d, hd⟩
    exact ((entryLeg R S).atEnd_action true x).trans
      (congrArg (atLabel (PatchInput.apply S)) (mapInverse_one R x))
  · intro X I U h m j
    refine ((entryLeg R S).atEnd_inverse true ⟨U, h, m⟩ j).trans ?_
    change S.inverse _ h (R.inverse _ h m (Cube.join j (Cube.endpoint _ true))) j = _
    rw [Cube.join_one, R.one]

theorem exit_end : (exitLeg R S).atEnd true = R := by
  apply Patching.ext
  · intro X I U h w d hd
    let x : PatchInput p X I := ⟨U, h, w, d, hd⟩
    exact ((exitLeg R S).atEnd_action true x).trans (S.one _ _ _)
  · intro X I U h m j
    refine ((exitLeg R S).atEnd_inverse true ⟨U, h, m⟩ j).trans ?_
    change S.inverse _ h (R.inverse _ h m j) (Cube.join j (Cube.endpoint _ true)) = _
    rw [Cube.join_one, S.one]

theorem entry_splice : (entryLeg R S).atEnd false = (spliceLeg R S false).atEnd false := by
  apply atEnd_ext
  · intro X I x
    exact congrArg (fun t => atLabel (PatchInput.apply S) (atLabel t x)) (adjustment R).begin_at.symm
  · intro X I x s
    exact congrArg (fun t => S.inverse _ x.covers (R.inverse _ x.covers x.val t) s) (Cube.join_zero s)

theorem splice_middle :
    (spliceLeg R S false).atEnd true = (spliceLeg R S true).atEnd false := by
  apply atEnd_ext
  · intro X I x
    exact congrArg (fun t => atLabel (PatchInput.apply S) (atLabel t x)) (adjustment R).middle.symm
  · intros
    rfl

theorem splice_exit : (spliceLeg R S true).atEnd true = (exitLeg R S).atEnd false := by
  apply atEnd_ext
  · intro X I x
    exact (congrArg (atLabel (PatchInput.apply S)) (adjustment_end R x)).trans (S.zero _ _ _).symm
  · intro X I x s
    exact congrArg (fun t => S.inverse _ x.covers (R.inverse _ x.covers x.val s) t) (Cube.join_zero s).symm

end SquareKit.Cubical.SmoothModes.PatchLine
