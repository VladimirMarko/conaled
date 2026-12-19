import Examples.SmoothBoxInput
import SquareKit.Internal.Cubical.SmoothNamedCoherence

/-! Use the decoder from the named matches and read the computation
of both coherence terms on a path variable. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothNamedCoherence
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter SmoothOpenCode
universe u

theorem actual :
    ∃ (N : PathCode flatCodes.{u}) (E : N.InductionAt) (D : N.Decoder E),
      ByElimination N.h N.branch N.code ∧ N.Induces Types.own E ∧ Nonempty (PathCode.Leaf D) := by
  obtain ⟨N, E, W, H, ⟨D⟩⟩ := SmoothOpenDecode.actual.{u}
  exact ⟨N, E, D, W, H, PathCode.leaf D⟩

variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (Z : PathCode.Leaf D)

theorem recovery (S : BoxInput.Run E (SmoothBoxInput.empty N) (BoxInput.boxPath Empty Empty)) :
    let i := N.code.innerCode.unit ≫ N.code.outerCode.unit
    let j := Z.n ≫ D.along
    Z.U.decode ≫ j = i ≫ D.decode ∧ Z.U.laws.inv ≫ i = j ≫ D.laws.inv ∧
    Z.U.laws.left.post i = D.laws.left.reindex i ∧ Z.U.laws.right.post j = D.laws.right.reindex j ∧
    Z.H.post j = S.beta.post D.along := by
  intro i j
  obtain ⟨_, h, k⟩ := PathCode.at_boxes Z
  exact ⟨h.forward, h.backward, h.left, h.right, k.trans
    (congrArg (Line.post · D.along) (BoxInput.same_branch D S).2.2.2.2.symm)⟩

theorem counit :
    let Q := (F.operations.pull N.h).pull N.marked.square
    ∃ U : AtType.Extended E (Z.U.counit_along N.marked.over Q)
        (pathOps N.marked.over Q) (Vertical.small_fibers (SmallFibers.pull
          (SmallFibers.pull N.small N.h) N.marked.square))
        (Z.H.post (counitPath Q N.ends)) (Flat.box (proj N.t N.ends)),
      U.line.atEnd false = Z.U.decode ≫ counitPath Q N.ends ∧
      U.line.atEnd true = exit (pathOps N.marked.over Q) ∧
      U.line.reindex (Flat.box (proj N.t N.ends)) = U.branch.line ∧
      U.branch.line.reindex (delta N.marked.reflIndex) =
        (AtType.on_leaf (i := Flat.box (proj N.t N.ends))
          (Z.U.counit_along N.marked.over Q)).line (U.branch.term.beta.atEnd false) := by
  intro Q
  obtain ⟨U⟩ := Z.counit
  exact ⟨U, U.start, U.finish, U.restrict, U.branch.compute.1.symm⟩

variable {G : FlatCodes.{u+1}} {M : PathCode G} {I : M.InductionAt} {J : M.Decoder I}
    (Y : PathCode.Leaf J) {σ : F.codes ⟶ G.codes} {f : F.total ⟶ G.total}
    (hf : f ≫ G.family = F.family ≫ delta σ)

include hf in
theorem natural :
    ∃ (w : N.B ⟶ M.B) (g : N.C ⟶ M.C) (v : g ≫ M.t = N.t ≫ delta (w.app here))
      (k : ∀ i, N.ends i ≫ g = delta (w.app here) ≫ M.ends i)
      (S : PathComposite (Flat.target M.t M.ends) (delta (f.app here ≫ M.x.app here))
        (Z.H.post (mapBoxPath v k)) (Y.H.reindex (delta (f.app here))).reverse)
      (U : AtType.Extended E (Z.U.natural_along v k Y.U)
        (targetOps M.marked.over ((G.operations.pull M.h).pull M.marked.square).lawful)
        (Vertical.small_fibers (Flat.small (SmallFibers.pull (SmallFibers.pull M.small M.h)
          M.marked.square))) S.path (Flat.box (proj N.t N.ends))),
      w ≫ M.l = N.l ≫ f ∧ g ≫ M.j = N.j ≫ w ∧
      U.line.atEnd false = Z.U.decode ≫ mapBoxPath v k ∧
      U.line.atEnd true = mapPathBox v k ≫ Y.U.decode ∧
      U.line.reindex (Flat.box (proj N.t N.ends)) = U.branch.line ∧
      (AtType.on_leaf (i := Flat.box (proj N.t N.ends))
        (Z.U.natural_along v k Y.U)).line (U.branch.term.beta.atEnd true) = S.path := by
  obtain ⟨w, g, v, k, S, _, z, _, d, ⟨U⟩⟩ := PathCode.natural Z Y hf
  exact ⟨w, g, v, k, S, U, z, d, U.start, U.finish, U.restrict, U.branch.compute.2⟩

end Examples.SmoothNamedCoherence
