import SquareKit.Internal.Cubical.SmoothRestrictedBranch
import SquareKit.Internal.Cubical.SmoothFixedCounit
import SquareKit.Internal.Cubical.SmoothFixedNatural

/-! Use the same restricted decoder and its specified computation in
both the counit comparison and naturality at a map of marked contexts. -/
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
    (D : Decoded M.point c)

namespace Restricted
open Flat.ReflexiveComparison
variable {M E P s c R D} (Z : M.Restricted E P s c R D)

theorem counit :
    Nonempty (AtType.Extended E (Z.U.counit_along M.over (P.pull M.square))
      (pathOps M.over (P.pull M.square)) (Vertical.small_fibers (SmallFibers.pull s M.square))
      (Z.H.post (counitPath (P.pull M.square) a)) (Flat.box (proj q a))) :=
  Z.U.fixed_counit E (NatTrans.congr_app Z.path here) M.over (P.pull M.square)
    (SmallFibers.pull s M.square) Z.H Z.above Z.start Z.finish

variable {K' L' : Context.{u+1}} {A' B' : Ordinary.{u+1}} {p' : A' ⟶ δ K'}
    {q' : B' ⟶ δ (A'.obj here)} {x' : δ K' ⟶ A'} {m' : B' ⟶ A'} {a' : Bool → (δ (A'.obj here) ⟶ B')}
    {N : Marked p' x' q' m' a'} {π' : K' ⟶ L'} {F : AtType π' (projection p' q' a') N.reflIndex}
    {Q : LocalOperations p'} {s' : SmallFibers.{u+1,u} p'}
    {c' : Extension (Flat.box p') (source q' a')}
    {b' : δ K' ⟶ N.boxPaths.total} {R' : N.Branch F Q s' c' b'}
    {D' : Decoded N.point c'} (Y : N.Restricted F Q s' c' R' D')
    {σ : K ⟶ K'} {f : A.obj here ⟶ A'.obj here} {g : B ⟶ B'}
    (h : g ≫ q' = q ≫ delta f) (k : ∀ t, a t ≫ g = delta f ≫ a' t)
    (e : x.app here ≫ f = σ ≫ x'.app here)

include e in
theorem natural :
    ∃ C : PathComposite (Flat.target q' a') (delta (σ ≫ x'.app here)) (Z.H.post (mapBoxPath h k)) (Y.H.reindex (delta σ)).reverse,
      Nonempty (AtType.Extended E (Z.U.natural_along h k Y.U)
        (targetOps N.over (Q.pull N.square).lawful)
        (Vertical.small_fibers (Flat.small (SmallFibers.pull s' N.square))) C.path (Flat.box (proj q a))) :=
  Z.U.fixed_natural E (NatTrans.congr_app Z.path here) Z.H Z.above Z.start Z.finish h k Y.U e
    N.over (Q.pull N.square) (SmallFibers.pull s' N.square) Y.H Y.above Y.start Y.finish

theorem at_map {w : A ⟶ A'} (hw : w ≫ p' = p ≫ delta σ) (j : x ≫ w = delta σ ≫ x') :
    ∃ (g : B ⟶ B') (h : g ≫ q' = q ≫ delta (w.app here))
      (k : ∀ t, a t ≫ g = delta (w.app here) ≫ a' t)
      (C : PathComposite (Flat.target q' a') (delta (σ ≫ x'.app here))
        (Z.H.post (mapBoxPath h k)) (Y.H.reindex (delta σ)).reverse),
      g ≫ m' = m ≫ w ∧
      Nonempty (AtType.Extended E (Z.U.natural_along h k Y.U)
        (targetOps N.over (Q.pull N.square).lawful)
        (Vertical.small_fibers (Flat.small (SmallFibers.pull s' N.square))) C.path (Flat.box (proj q a))) := by
  obtain ⟨g, h, k, l⟩ := lift_endpoints M.square N.square M.over N.over M.left M.right
    N.left N.right hw j
  obtain ⟨C, t⟩ := Z.natural Y h k (NatTrans.congr_app j here)
  exact ⟨g, h, k, C, l, t⟩

end Restricted
end SquareKit.Cubical.SmoothModes.Crisp.Marked
