import SquareKit.Internal.Cubical.SmoothFixedRecovery
import Examples.SmoothFixedDecode

/-! Carry the chosen crisp and ordinary induction terms through both Code matches. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFixedRecovery
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (delta (p.app here))) (l : x ≫ m = Flat.eval A)
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x t j a) (E : AtType (p.app here) (Marked.projection q t a) M.reflIndex)
    (c : Extension (Flat.box q) (source t a))

def OrdinaryRecovery : Prop :=
    ∃ (b : δ (A.obj here) ⟶ M.boxPaths.total)
      (R : M.Branch E (P.pull h) (SmallFibers.pull s h) c b) (D : Decoded M.point c)
      (J : M.Recovery E (P.pull h) (SmallFibers.pull s h) c R D)
      (i : Flat.space q ⟶ pullback (Flat.display p) (Flat.display p)) (Y : Extension i c.display)
      (z : Flat.space p ⟶ Y.space) (hz : z ≫ Y.display = diag p)
      (n : M.boxPaths.total ⟶ (singleton (diag_over p)).total)
      (f : Y.space ⟶ (singleton (diag_over p)).total) (v : VerticalInverse Y.display (pairPaths p) f)
      (r : Flat.space p ⟶ (singleton (diag_over p)).total)
      (L : Line (Flat.space p) (singleton (diag_over p)).total),
      D.reflPath = M.reflPath ∧ D.reflBox = b ∧ Flat.inner c ≫ D.decode = R.value ∧
      IsPullback i (Flat.display q) (pairBase p) (Flat.box p) ∧
      i ≫ pullback.snd _ _ = Flat.change h ∧
      centerCode D ≫ Y.unit = Flat.box p ≫ z ∧
      IsPullback n M.boxPaths.display (pairPaths p) i ∧
      (singleton (diag_over p)).line n = (M.boxPaths.line (𝟙 _)).post i ∧
      v.Restricts D.laws Y.unit n ∧
      v.left.reindex (Flat.inner c ≫ Y.unit) = J.crisp.line.post Y.unit ∧
      v.right.reindex n =
        ((Recenter.recover_along (intro_over q M.point) D.laws).line (J.ordinary.lift.atEnd true)).post n ∧
      v.inv = (codeLift (diag_over p) (Composition.pull Decoding.local_lawful Y.decoded) hz).atEnd true ∧
      (singleton (diag_over p)).line r = Line.const (diag p) ∧
      L.Above (pairPaths p) (Line.const (diag p)) ∧ L.atEnd false = z ≫ f ∧ L.atEnd true = r ∧
      L.reindex (Flat.box p) = R.beta.post n

include l in
theorem ordinary : OrdinaryRecovery P s h M E c := by
  obtain ⟨b, H, T, ⟨R⟩⟩ := M.box_path E (P.pull h) (SmallFibers.pull s h) c
  obtain ⟨D, u, w, ⟨J⟩⟩ := M.recover E (P.pull h) (SmallFibers.pull s h) c R H T
  obtain ⟨i, Y, e, o, hc, _⟩ := outer_code h P c
  obtain ⟨z, hz, n, f, v, d, k, y, B, F⟩ := both_decode h l e o D Y hc P
  have A₀ : R.beta.Above M.boxPaths.display
      (Line.const (delta (D.reflPath.app here) ≫ Flat.inner c ≫ c.display)) := by
    rw [u]
    exact R.vertical
  have A₁ : R.beta.atEnd false = delta (D.reflPath.app here) ≫ Flat.inner c ≫ D.decode := by
    rw [u]
    exact R.start.trans (congrArg (delta M.reflIndex ≫ ·) J.branch.symm)
  obtain ⟨r, _, y', _, L, S, U, V, W⟩ := both_beta h l e o D P hz d k y B R.beta
    A₀ (A₁.trans (Category.assoc _ _ _).symm)
    (R.finish.trans w.symm)
  refine ⟨b, R, D, J, i, Y, z, hz, n, f, v, r, L, u, w, J.branch, e, o, d, k, y, B,
    ?_, ?_, F, y', S, U, V, W⟩
  · rw [← J.left]
    exact congrArg (fun K => Line.reindex K (Flat.inner c)) B.left.symm
  · rw [← J.right, B.right]

theorem at_type :
    ∃ (c : Extension (Flat.box q) (source t a)),
      Composition.pull c.filled c.unit_square = (sourceOps M.over ((P.pull h).pull M.square).lawful).comp ∧
      c.patch.pull c.unit_square = (sourceOps M.over ((P.pull h).pull M.square).lawful).patch ∧
      OrdinaryRecovery P s h M (SmoothFixedDecode.atDecoder P s h l M) c := by
  obtain ⟨c, i, j⟩ := match_code M.square M.over (P.pull h) (SmallFibers.pull s h)
  exact ⟨c, i, j, ordinary P s h l M _ c⟩

end Examples.SmoothFixedRecovery
