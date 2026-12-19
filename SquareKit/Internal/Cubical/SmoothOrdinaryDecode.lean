import SquareKit.Internal.Cubical.SmoothOrdinaryCode
import SquareKit.Internal.Cubical.SmoothPathChange

/-! Assemble both ordinary arguments of Code. Keep the inverse given
by transport and extend the computation path relative to the first match. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u
namespace Flat
open Points StageFilling Recenter Mixed Vertical
variable {K : Presheaf.Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {x : δ (A.obj here) ⟶ B} (hx : x ≫ q = 𝟙 _) (l : x ≫ m = eval A)
    {i : space q ⟶ pullback (display p) (display p)}
    (e : IsPullback i (display q) (pairBase p) (box p))
    (w : i ≫ pullback.snd _ _ = change h)

variable {t : C ⟶ δ (B.obj here)} {a : Bool → (δ (B.obj here) ⟶ C)}
    {c : Extension (box q) (source t a)} (D : Decoded hx c)
    (b : Extension i c.display)
    (recov : Composition.pull b.filled b.unit_square = Composition.pull Decoding.local_lawful c.decoded)

variable {hx}
abbrev pairPaths (p : A ⟶ δ K) := (singleton (diag_over p)).display
variable (P : LocalOperations p)

include e w l recov P in
theorem both_decode :
    ∃ (z : space p ⟶ b.space) (hz : z ≫ b.display = diag p)
      (n : (singleton (intro_over q hx)).total ⟶ (singleton (diag_over p)).total)
      (f : b.space ⟶ (singleton (diag_over p)).total)
      (v : VerticalInverse b.display (pairPaths p) f),
      centerCode D ≫ b.unit = box p ≫ z ∧
      IsPullback n (singleton (intro_over q hx)).display (pairPaths p) i ∧
      (singleton (diag_over p)).line n = ((singleton (intro_over q hx)).line (𝟙 _)).post i ∧
      v.Restricts D.laws b.unit n ∧
      v.inv = (codeLift (diag_over p) (Composition.pull Decoding.local_lawful b.decoded) hz).atEnd true := by
  obtain ⟨z, hz, d⟩ := diag_code h l e w D b
  obtain ⟨n, u, g⟩ := singleton_change (intro_over q hx) (diag_over p) e (diag_box h hx l e w)
  obtain ⟨r, a, y⟩ := refl_point (diag_over p)
  obtain ⟨_, _, t, _⟩ := encode (diag_over p) b.filled hz a y
  have j := codeLift_change (intro_over q hx) (diag_over p) e b.unit_square b.filled
    (centerCode_over D) hz d u.w g
  rw [recov] at j
  have k := D.encode
  rw [D.chosen] at k
  rw [← k] at j
  let Q : LocalOperations (display p) := ⟨_, filled P.lawful, patch p⟩
  let R := Q.pull (IsPullback.of_hasPullback (display p) (display p)).flip
  have L : LocalLifting i := LocalLifting.base_change (LocalLifting.leaf _) e R.lawful
  obtain ⟨f, v, o, b⟩ := L.extend_with b.unit_square u ⟨_, b.filled, b.patch⟩
    (R.paths (singleton (diag_over p))) D.laws t j
  exact ⟨z, hz, n, f, v, d, u, g, o, b⟩

variable {b} {z : space p ⟶ b.space} (hz : z ≫ b.display = diag p)
    {n : (singleton (intro_over q hx)).total ⟶ (singleton (diag_over p)).total}
    {f : b.space ⟶ (singleton (diag_over p)).total}
    {v : VerticalInverse b.display (pairPaths p) f}
    (d : centerCode D ≫ b.unit = box p ≫ z)
    (u : IsPullback n (singleton (intro_over q hx)).display (pairPaths p) i)
    (g : (singleton (diag_over p)).line n = ((singleton (intro_over q hx)).line (𝟙 _)).post i)
    (o : v.Restricts D.laws b.unit n)
include e w l hz d u g o P in
/-- Extend the supplied computation, preserving its entire line on the first leaf. -/
theorem both_beta (H : Line (raw.obj A) (singleton (intro_over q hx)).total)
    (j : H.Above (singleton (intro_over q hx)).display
      (Line.const (centerCode D ≫ c.display)))
    (k : H.atEnd false = centerCode D ≫ D.decode)
    (m : H.atEnd true = D.reflBox) :
    ∃ r : space p ⟶ (singleton (diag_over p)).total, r ≫ pairPaths p = diag p ∧
      (singleton (diag_over p)).line r = Line.const (diag p) ∧ D.reflBox ≫ n = box p ≫ r ∧
      ∃ L : Line (space p) (singleton (diag_over p)).total,
        L.Above (pairPaths p) (Line.const (diag p)) ∧ L.atEnd false = z ≫ f ∧
        L.atEnd true = r ∧ L.reindex (box p) = H.post n := by
  obtain ⟨r, a, y⟩ := refl_point (diag_over p)
  have s := diag_box h hx l e w
  have t : D.reflBox ≫ n = box p ≫ r := by
    apply (singleton (diag_over p)).line_ext
    · erw [Category.assoc, u.w, ← Category.assoc, D.base, s, Category.assoc, a]
      rfl
    · erw [Along.line_pre, g, Along.line_pre, y]
      have j := (singleton (intro_over q hx)).line_pre (𝟙 _) D.reflBox
      rw [Category.comp_id, D.line] at j
      exact (congrArg (fun L => Line.post L i) j.symm).trans (congrArg Line.const s)
  refine ⟨r, a, y, t, ?_⟩
  let Q : LocalOperations (display p) := ⟨_, filled P.lawful, patch p⟩
  let R := Q.pull (IsPullback.of_hasPullback (display p) (display p)).flip
  let S := R.paths (singleton (diag_over p))
  have c' : (H.post n).Above (pairPaths p) (Line.const (box p ≫ diag p)) := by
    intro Z I a j'
    have eq : (centerCode D ≫ c.display) ≫ i = box p ≫ diag p := by rw [centerCode_over, s]
    erw [← eq]
    exact (congrArg (fun b => atLabel b (H.val a j')) u.w).trans (congrArg (atLabel i) (j a j'))
  obtain ⟨L, M, N, U, E⟩ := LocalLifting.line (LocalLifting.leaf _) S.patch S.lawful
    (show (z ≫ f) ≫ pairPaths p = diag p by rw [Category.assoc, v.over, hz])
    a _ c' (by
      change H.atEnd false ≫ n = _
      erw [k, Category.assoc (centerCode D) D.decode, o.forward, ← Category.assoc (centerCode D) b.unit]
      exact (congrArg (· ≫ f) d).trans (Category.assoc _ _ _)) ((congrArg (· ≫ n) m).trans t)
  exact ⟨L, M, N, U, E⟩

def pairEnds (p : A ⟶ δ K) : Bool → (pullback (display p) (display p) ⟶ space p)
  | false => pairBase p
  | true => pullback.snd _ _

theorem pair_along (p : A ⟶ δ K) :
    Along (display p) (pairBase p ≫ display p) (pairEnds p) := by
  constructor
  intro j
  cases j
  · rfl
  · exact pullback.condition.symm

theorem pair_change (p : A ⟶ δ K) :
    ∃ j : Along.Change (singleton (diag_over p)) (pair_along p) (pullback.snd _ _) (𝟙 _), IsIso j.map := by
  obtain ⟨j, e, l⟩ := (singleton (diag_over p)).change (pair_along p)
    (IsPullback.of_hasPullback (display p) (display p)).flip (i := 𝟙 _) (by
      intro k
      cases k
      · change (pairBase p ≫ diag p) ≫ pullback.snd _ _ = 𝟙 _ ≫ pairBase p
        rw [Category.assoc, diag, pullback.lift_snd, Category.comp_id, Category.id_comp]
      · rfl)
  exact ⟨⟨j, e, l⟩, e.isIso_fst_of_isIso⟩

end Flat
end SquareKit.Cubical.SmoothModes
