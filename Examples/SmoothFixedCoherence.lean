import Examples.SmoothFixedRecovery
import SquareKit.Internal.Cubical.SmoothFixedCoherence

/-! Recover the counit and naturality terms at two specializations
of the rule from the local universe. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFixedCoherence
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp SmoothFixedDecode
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (delta (p.app here))) (l : x ≫ m = Flat.eval A)
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x t j a)

structure Comparison where
  code : Extension (Flat.box q) (source t a)
  composition : Composition.pull code.filled code.unit_square =
    (sourceOps M.over ((P.pull h).pull M.square).lawful).comp
  patch : code.patch.pull code.unit_square = (sourceOps M.over ((P.pull h).pull M.square).lawful).patch
  point : δ (A.obj here) ⟶ M.boxPaths.total
  branch : M.Branch (atDecoder P s h l M) (P.pull h) (SmallFibers.pull s h) code point
  decoder : Decoded M.point code
  recovery : M.Recovery (atDecoder P s h l M) (P.pull h) (SmallFibers.pull s h) code branch decoder
  leaf : M.Restricted (atDecoder P s h l M) (P.pull h) (SmallFibers.pull s h) code branch decoder
  path : decoder.reflPath = M.reflPath
  box : decoder.reflBox = point

theorem at_type : Nonempty (Comparison P s h l M) := by
  obtain ⟨c, o, t₀, b, R, D, J, _, _, _, _, _, _, _, _, _, i, j, _⟩ :=
    SmoothFixedRecovery.at_type P s h l M
  obtain ⟨Z⟩ := M.restricted _ _ _ c R D i j J.branch
  exact ⟨⟨c, o, t₀, b, R, D, J, Z, i, j⟩⟩

variable {P s h l M} (X : Comparison P s h l M)

theorem counit :
    let Q := (P.pull h).pull M.square
    ∃ U : AtType.Extended (atDecoder P s h l M) (X.leaf.U.counit_along M.over Q)
        (pathOps M.over Q) (Vertical.small_fibers (SmallFibers.pull (SmallFibers.pull s h) M.square))
        (X.leaf.H.post (counitPath Q a)) (Flat.box (proj t a)),
      X.leaf.H.post X.leaf.n = X.branch.beta ∧
      U.line.atEnd false = X.leaf.U.decode ≫ counitPath Q a ∧
      U.line.atEnd true = exit (pathOps M.over Q) ∧
      U.line.reindex (Flat.box (proj t a)) = U.branch.line := by
  intro Q
  obtain ⟨U⟩ := X.leaf.counit
  exact ⟨U, X.leaf.compute, U.start, U.finish, U.restrict⟩

variable {A' B' C' : Ordinary.{u+1}} {p' : A' ⟶ δ K}
    {P' : LocalOperations p'} {s' : SmallFibers.{u+1,u} p'}
    {q' : B' ⟶ δ (A'.obj here)} {m' : B' ⟶ A'} {x' : δ (A'.obj here) ⟶ B'}
    {h' : IsPullback m' q' p' (delta (p'.app here))} {l' : x' ≫ m' = Flat.eval A'}
    {t' : C' ⟶ δ (B'.obj here)} {j' : C' ⟶ B'} {a' : Bool → (δ (B'.obj here) ⟶ C')}
    {N : Marked q' x' t' j' a'} (Y : Comparison P' s' h' l' N)
    {f : A ⟶ A'} (hf : f ≫ p' = p)

include hf in
theorem natural :
    ∃ (w : B ⟶ B') (g : C ⟶ C') (v : g ≫ t' = t ≫ delta (w.app here))
      (k : ∀ i, a i ≫ g = delta (w.app here) ≫ a' i)
      (S : PathComposite (Flat.target t' a') (delta (f.app here ≫ x'.app here))
        (X.leaf.H.post (mapBoxPath v k)) (Y.leaf.H.reindex (delta (f.app here))).reverse)
      (U : AtType.Extended (atDecoder P s h l M) (X.leaf.U.natural_along v k Y.leaf.U)
        (targetOps N.over ((P'.pull h').pull N.square).lawful)
        (Vertical.small_fibers (Flat.small (SmallFibers.pull (SmallFibers.pull s' h') N.square)))
        S.path (Flat.box (proj t a))),
      w ≫ q' = q ≫ delta (f.app here) ∧ w ≫ m' = m ≫ f ∧
      x ≫ w = delta (f.app here) ≫ x' ∧ g ≫ j' = j ≫ w ∧
      U.line.atEnd false = X.leaf.U.decode ≫ mapBoxPath v k ∧
      U.line.atEnd true = mapPathBox v k ≫ Y.leaf.U.decode ∧
      U.line.reindex (Flat.box (proj t a)) = U.branch.line := by
  obtain ⟨w, v, z⟩ := lift_map h h' hf (NatTrans.congr_app hf here)
  have e : x ≫ w = delta (f.app here) ≫ x' := by
    apply h'.hom_ext
    · rw [Category.assoc, z, ← Category.assoc, l, Category.assoc, l']
      exact (constantMode.adjunction.counit.naturality f).symm
    · rw [Category.assoc, v, ← Category.assoc, M.point, Category.id_comp, Category.assoc,
        N.point, Category.comp_id]
  obtain ⟨g, u, k, S, d, ⟨U⟩⟩ := X.leaf.at_map Y.leaf v e
  exact ⟨w, g, u, k, S, U, v, z, e, d, U.start, U.finish, U.restrict⟩

end Examples.SmoothFixedCoherence
