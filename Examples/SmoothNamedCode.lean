import Examples.SmoothFixedRecovery
import SquareKit.Internal.Cubical.SmoothNamedInduction

/-! Use both named extensions for the decoder and recover code-refl
on the diagonal in the total space of the universe. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothNamedCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (delta (p.app here))) (l : x ≫ m = Flat.eval A)
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x t j a)

def exchangeAt :=
  Pair.instanceAt (M.square.paste_horiz (h.paste_horiz (Decoding.classifyLocal s P).square))
    M.over Pair.localRule

variable (N : NamedCode h (codeBranch P s h M))

abbrev Trace (H : M.WithExchange (exchangeAt P s h M).inverse N.innerCode) :=
  Diagonal.Binding (H.presentation (P.pull h)) (p.app here) M.diagonal Decoding.decoderOps.{u}

include l in
theorem diagonal_decode :
    ∃ (N : NamedCode h (codeBranch P s h M))
      (H : M.WithExchange (exchangeAt P s h M).inverse N.innerCode)
      (J : Trace P s h M N H),
      let E := AtType.generic M.diagonal J.rule
      ∃ (b : δ (A.obj here) ⟶ M.boxPaths.total)
        (R : M.Branch E (P.pull h) (SmallFibers.pull s h) N.innerCode b)
        (D : Decoded M.point N.innerCode)
        (_ : M.Recovery E (P.pull h) (SmallFibers.pull s h) N.innerCode R D)
        (z : Flat.space p ⟶ N.outerCode.space)
        (n : M.boxPaths.total ⟶ (singleton (diag_over p)).total)
        (f : N.outerCode.space ⟶ (singleton (diag_over p)).total)
        (v : VerticalInverse N.outerCode.display (pairPaths p) f),
        v.Restricts D.laws N.outerCode.unit n ∧
        z ≫ N.outerCode.display = diag p ∧
        (Flat.box p ≫ diag p) ≫ N.outerCode.code = raw.map x ≫ (codeBranch P s h M).code ∧
        (Flat.box p ≫ z) ≫ N.outerCode.front =
          (raw.map M.reflPath ≫ Flat.box (proj t a)) ≫ (codeBranch P s h M).map := by
  obtain ⟨N, _⟩ := path_code P s h M
  obtain ⟨H, ⟨J⟩⟩ := Identity.at_names P s h M N (exchangeAt P s h M).inverse
  refine ⟨N, H, J, ?_⟩
  let E := AtType.generic M.diagonal J.rule
  have hc := N.outer_leaf.recover.1
  obtain ⟨b, H, T, ⟨R⟩⟩ := M.box_path E (P.pull h) (SmallFibers.pull s h) N.innerCode
  obtain ⟨D, u, _, ⟨J⟩⟩ := M.recover E (P.pull h) (SmallFibers.pull s h) N.innerCode R H T
  obtain ⟨z, hz, n, f, v, d, _, _, B, _⟩ :=
    both_decode h l N.square N.second D N.outerCode hc P
  refine ⟨b, R, D, J, z, n, f, v, B, hz, ?_, ?_⟩
  · rw [← diag_box h M.point l N.square N.second]
    erw [introMap, Category.assoc, Category.assoc, ← Category.assoc (Flat.box q), N.branch]
    rfl
  · rw [← d, centerCode, u]
    erw [Flat.inner, Category.assoc, Category.assoc, Category.assoc, ← Category.assoc N.innerCode.unit,
      N.restrict.map]
    exact (Category.assoc _ _ _).symm
end Examples.SmoothNamedCode
