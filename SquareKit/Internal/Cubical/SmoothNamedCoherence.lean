import SquareKit.Internal.Cubical.SmoothFixedCoherence
import SquareKit.Internal.Cubical.SmoothOpenDecode

/-! Restrict the inverse data of the named comparison through both
boxes. Transport the marked first argument along a map over a change
of type parameters before applying the path-valued rule. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u

theorem VerticalInverse.Restricts.trans
    {A B W X Y V S T U : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ W} {r : X ⟶ V} {s : Y ⟶ V}
    {i : S ⟶ U} {j : T ⟶ U} {f : A ⟶ B} {g : X ⟶ Y} {h : S ⟶ T}
    {v : VerticalInverse p q f} {w : VerticalInverse r s g} {z : VerticalInverse i j h}
    {a : X ⟶ A} {b : Y ⟶ B} {c : S ⟶ X} {d : T ⟶ Y}
    (l : v.Restricts w a b) (k : w.Restricts z c d) :
    v.Restricts z (c ≫ a) (d ≫ b) := by
  constructor
  · rw [← Category.assoc, k.forward, Category.assoc, l.forward, Category.assoc]
  · rw [← Category.assoc, k.backward, Category.assoc, l.backward, Category.assoc]
  · exact (congrArg (Line.post · a) k.left).trans (congrArg (Line.reindex · c) l.left)
  · exact (congrArg (Line.post · b) k.right).trans (congrArg (Line.reindex · d) l.right)

namespace Crisp.Syntax.PathCode
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} (D : N.Decoder E)

abbrev Leaf :=
  N.marked.Restricted E (F.operations.pull N.h) (SmallFibers.pull N.small N.h)
    N.code.innerCode D.branch D.based

theorem leaf : Nonempty (Leaf D) :=
  N.marked.restricted _ _ _ _ D.branch D.based D.path D.point D.recovery.branch

variable {D} (Z : Leaf D)

theorem at_boxes :
    IsPullback (Z.n ≫ D.along) (Flat.target N.t N.ends) (pairPaths F.family)
      (Flat.box N.q ≫ N.code.first) ∧
    D.laws.Restricts Z.U.laws (N.code.innerCode.unit ≫ N.code.outerCode.unit) (Z.n ≫ D.along) ∧
    Z.H.post (Z.n ≫ D.along) = D.branch.beta.post D.along :=
  ⟨Z.square.paste_horiz D.square, D.restricts.trans Z.laws,
    congrArg (Line.post · D.along) Z.compute⟩

variable {G : FlatCodes.{u+1}} {M : PathCode G} {I : M.InductionAt} {J : M.Decoder I}
    (Y : Leaf J) {σ : F.codes ⟶ G.codes} {f : F.total ⟶ G.total}
    (hf : f ≫ G.family = F.family ≫ delta σ)

include hf in
theorem natural :
    ∃ (w : N.B ⟶ M.B) (g : N.C ⟶ M.C) (v : g ≫ M.t = N.t ≫ delta (w.app here))
      (k : ∀ i, N.ends i ≫ g = delta (w.app here) ≫ M.ends i)
      (S : PathComposite (Flat.target M.t M.ends) (delta (f.app here ≫ M.x.app here))
        (Z.H.post (mapBoxPath v k)) (Y.H.reindex (delta (f.app here))).reverse),
      w ≫ M.q = N.q ≫ delta (f.app here) ∧ w ≫ M.l = N.l ≫ f ∧
      N.x ≫ w = delta (f.app here) ≫ M.x ∧ g ≫ M.j = N.j ≫ w ∧
      Nonempty (AtType.Extended E (Z.U.natural_along v k Y.U)
        (targetOps M.marked.over ((G.operations.pull M.h).pull M.marked.square).lawful)
        (Vertical.small_fibers (Flat.small (SmallFibers.pull (SmallFibers.pull M.small M.h)
          M.marked.square))) S.path (Flat.box (proj N.t N.ends))) := by
  have sq : (N.l ≫ f) ≫ G.family = (N.q ≫ delta (f.app here)) ≫ delta (G.family.app here) := by
    erw [Category.assoc, hf, ← Category.assoc, N.h.w, Category.assoc, Category.assoc]
    exact congrArg (N.q ≫ ·) (congrArg delta (NatTrans.congr_app hf here).symm)
  let w := M.h.lift _ _ sq
  have v : w ≫ M.q = N.q ≫ delta (f.app here) := M.h.lift_snd _ _ _
  have z : w ≫ M.l = N.l ≫ f := M.h.lift_fst _ _ _
  have e : N.x ≫ w = delta (f.app here) ≫ M.x := by
    apply M.h.hom_ext
    · rw [Category.assoc, z, ← Category.assoc, N.center, Category.assoc, M.center]
      exact (constantMode.adjunction.counit.naturality f).symm
    · rw [Category.assoc, v, ← Category.assoc, N.marked.point, Category.id_comp, Category.assoc,
        M.marked.point, Category.comp_id]
  obtain ⟨g, u, k, S, d, U⟩ := Z.at_map Y v e
  exact ⟨w, g, u, k, S, v, z, e, d, U⟩

end Crisp.Syntax.PathCode
end SquareKit.Cubical.SmoothModes
