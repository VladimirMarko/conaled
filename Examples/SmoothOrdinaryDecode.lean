import Examples.SmoothBasedDecode
import SquareKit.Internal.Cubical.SmoothOrdinaryDecode

/-! Read both computation paths and the two successive restrictions
of the equivalence starting from the closed exchange rule. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothOrdinaryDecode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {K : Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {t : C ⟶ δ (B.obj here)} {j : C ⟶ B}
    (k : IsPullback j t q (delta (q.app here)))

include P s h k in
theorem ordinary :
    ∃ (x : δ (A.obj here) ⟶ B) (hx : x ≫ q = 𝟙 _)
      (a : Bool → (δ (B.obj here) ⟶ C)) (ha : ∀ r, a r ≫ t = 𝟙 _)
      (c : Extension (Flat.box q) (source t a)) (D : Decoded hx c)
      (i : Flat.space q ⟶ pullback (Flat.display p) (Flat.display p)) (b : Extension i c.display)
      (z : Flat.space p ⟶ b.space) (hz : z ≫ b.display = diag p)
      (f : b.space ⟶ (singleton (diag_over p)).total) (v : VerticalInverse b.display (pairPaths p) f)
      (r : Flat.space p ⟶ (singleton (diag_over p)).total)
      (U : ReflexiveComparison t a (x.app here))
      (N : paths (Flat.display t) (introEnds t a) ⟶ (singleton (diag_over p)).total),
      x ≫ m = Flat.eval A ∧ a false ≫ j = raw.map q ≫ x ∧ a true ≫ j = Flat.eval B ∧
      IsPullback i (Flat.display q) (pairBase p) (Flat.box p) ∧
      i ≫ pullback.snd _ _ = Flat.change h ∧
      centerCode D ≫ b.unit = Flat.box p ≫ z ∧
      v.inv = (codeLift (diag_over p) (Composition.pull Decoding.local_lawful b.decoded) hz).atEnd true ∧
      r ≫ pairPaths p = diag p ∧ (singleton (diag_over p)).line r = Line.const (diag p) ∧
      Witness.Joined (pairPaths p) (diag p) (z ≫ f) r ∧
      Witness.Joined b.display (diag p) (r ≫ v.inv) z ∧
      v.Restricts U.laws (c.unit ≫ b.unit) N ∧ U.path = D.reflPath ∧
      Witness.Joined (proj t a) (source t a)
        (U.decode ≫ Flat.ap ((P.pull h).pull k).patch ((P.pull h).pull k).lawful a)
        (pathsCounit ((P.pull h).pull k).patch ((P.pull h).pull k).lawful ha) := by
  have w : Flat.eval A ≫ p = 𝟙 _ ≫ delta (p.app here) :=
    (Flat.eval_over p).trans (Category.id_comp _).symm
  have hx := h.lift_snd _ _ w
  have l := h.lift_fst _ _ w
  obtain ⟨a, ha, c, D, U, N, l', r', L, y, Y⟩ :=
    SmoothBasedDecode.coherent (P.pull h) (SmallFibers.pull s h) hx k
  obtain ⟨i, b, e, o, hc, _⟩ := outer_code h P c
  obtain ⟨z, hz, n, f, v, d, u, g, B, E⟩ := both_decode h l e o D b hc P
  obtain ⟨H, A₀, A₁, A₂⟩ := D.beta
  have C : centerCode D ≫ c.display = raw.map D.reflPath ≫ inner c ≫ c.display := Category.assoc _ _ _
  rw [← C] at A₀
  obtain ⟨r, a', y', _, T, M, S, F, _⟩ :=
    both_beta h l e o D P hz d u g B H
      A₀ (A₁.trans (Category.assoc _ _ _).symm) A₂
  obtain ⟨_, _, _, R⟩ := encode (diag_over p) b.filled hz a' y'
  refine ⟨_, hx, a, ha, c, D, i, b, z, hz, f, v, r, U, N ≫ n, l, l', r', e, o,
    d, E, a', y', ⟨T, M, S, F⟩, ?_, B.paste L, y, Y⟩
  rw [a'] at R
  rw [E]
  exact R

end Examples.SmoothOrdinaryDecode