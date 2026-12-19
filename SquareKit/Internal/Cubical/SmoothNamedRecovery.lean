import SquareKit.Internal.Cubical.SmoothFixedRecovery
import SquareKit.Internal.Cubical.SmoothOrdinaryDecode
import SquareKit.Internal.Cubical.SmoothNamedCode

/-! Use both named extensions for the decoder and recover code-refl
on the diagonal in the total space of the universe. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Named
open CategoryTheory Limits Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (delta (p.app here))) (l : x ≫ m = Flat.eval A)
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x t j a)

variable {T : LocalOperations (Flat.source t a)} (C₁ : LocalCode T Decoding.decoderOps.{u})
variable (N : NamedCode h C₁)

variable (E : AtType (p.app here) (Marked.projection q t a) M.reflIndex)
structure Comparison where
  base : δ (A.obj here) ⟶ M.boxPaths.total
  branch : M.Branch E (P.pull h) (SmallFibers.pull s h) N.innerCode base
  based : Decoded M.point N.innerCode
  path : based.reflPath = M.reflPath
  point : based.reflBox = base
  recovery : M.Recovery E (P.pull h) (SmallFibers.pull s h) N.innerCode branch based
  sectionMap : Flat.space p ⟶ N.outerCode.space
  over : sectionMap ≫ N.outerCode.display = diag p
  along : M.boxPaths.total ⟶ (singleton (diag_over p)).total
  decode : N.outerCode.space ⟶ (singleton (diag_over p)).total
  laws : VerticalInverse N.outerCode.display (pairPaths p) decode
  center : centerCode based ≫ N.outerCode.unit = Flat.box p ≫ sectionMap
  square : IsPullback along M.boxPaths.display (pairPaths p) N.first
  line : (singleton (diag_over p)).line along = (M.boxPaths.line (𝟙 _)).post N.first
  restricts : laws.Restricts based.laws N.outerCode.unit along
  encode : laws.inv =
    (codeLift (diag_over p) (Composition.pull Decoding.local_lawful N.outerCode.decoded) over).atEnd true

include l in
theorem comparison : Nonempty (Comparison P s h M C₁ N E) := by
  obtain ⟨b, H, T, ⟨R⟩⟩ := M.box_path E (P.pull h) (SmallFibers.pull s h) N.innerCode
  obtain ⟨D, u, w, ⟨J⟩⟩ := M.recover E (P.pull h) (SmallFibers.pull s h) N.innerCode R H T
  obtain ⟨z, hz, n, f, v, d, k, y, B, F⟩ :=
    both_decode h l N.square N.second D N.outerCode N.outer_leaf.recover.1 P
  exact ⟨⟨b, R, D, u, w, J, z, hz, n, f, v, d, k, y, B, F⟩⟩

namespace Comparison
variable {P s h M C₁ N E} (D : Comparison P s h M C₁ N E)

theorem computes :
    (Flat.box p ≫ D.sectionMap) ≫ N.outerCode.front =
      (raw.map M.reflPath ≫ Flat.box (proj t a)) ≫ C₁.map := by
  rw [← D.center, centerCode, D.path]
  erw [Flat.inner, Category.assoc, Category.assoc, Category.assoc, ← Category.assoc N.innerCode.unit,
    N.restrict.map]
  exact (Category.assoc _ _ _).symm

theorem box_path :
    (Flat.inner N.innerCode ≫ N.outerCode.unit) ≫ D.decode = D.branch.value ≫ D.along := by
  rw [Category.assoc, ← D.restricts.forward, ← Category.assoc, D.recovery.branch]
  rfl

include l in
theorem beta :
    ∃ r : Flat.space p ⟶ (singleton (diag_over p)).total, r ≫ pairPaths p = diag p ∧
      (singleton (diag_over p)).line r = Line.const (diag p) ∧ D.based.reflBox ≫ D.along = Flat.box p ≫ r ∧
      ∃ L : Line (Flat.space p) (singleton (diag_over p)).total,
        L.Above (pairPaths p) (Line.const (diag p)) ∧ L.atEnd false = D.sectionMap ≫ D.decode ∧
        L.atEnd true = r ∧ L.reindex (Flat.box p) = D.branch.beta.post D.along := by
  refine both_beta h l N.square N.second D.based P D.over D.center D.square D.line D.restricts
    D.branch.beta ?_ ?_ (D.branch.finish.trans D.point.symm)
  · change D.branch.beta.Above M.boxPaths.display
      (Line.const (delta (D.based.reflPath.app here) ≫ Flat.inner N.innerCode ≫ N.innerCode.display))
    rw [D.path]
    exact D.branch.vertical
  · rw [centerCode, D.path, Category.assoc, D.recovery.branch]
    exact D.branch.start

end Comparison
end SquareKit.Cubical.SmoothModes.Crisp.Named
