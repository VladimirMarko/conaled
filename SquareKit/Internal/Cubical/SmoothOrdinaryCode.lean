import SquareKit.Internal.Cubical.SmoothFlatPreservation

/-! Compare chosen transport with restriction. Lift the reflexivity
code from the generic first leaf to the full diagonal. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree
universe u
namespace Composition
variable {W V A B P R : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ V}
    {i : A ⟶ B} {j : W ⟶ V} (h : IsPullback i p q j)
    {F : Composition p} {G : Composition q} (hg : G.Lawful)

include h hg in
theorem transport_change (r : pull hg h = F)
    {L : Line P W} {K : Line R V} {a : P ⟶ A} {b : R ⟶ B}
    (v : a ≫ p = L.atEnd false) (w : b ≫ q = K.atEnd false)
    {m : P ⟶ R} (e : L.post j = K.reindex m) (k : a ≫ i = m ≫ b) :
    (F.followLine L a v).atEnd true ≫ i = m ≫ (G.followLine K b w).atEnd true := by
  subst F
  have s : (m ≫ b) ≫ q = (K.reindex m).atEnd false :=
    (Category.assoc _ _ _).trans (congrArg (m ≫ ·) w)
  have t : m ≫ (G.followLine K b w).atEnd true =
      (G.followLine (K.reindex m) (m ≫ b) s).atEnd true :=
    congrArg (fun H => Line.atEnd H true) (Recenter.follow_pre G w hg m)
  rw [t, followLine, followLine, fill_finish _ _ (pull_lawful hg h), fill_finish _ _ hg, pull_label]
  exact G.comp_congr _ e rfl k (fun _ hx => False.elim (Bool.false_ne_true hx))
end Composition

namespace Recenter
open Vertical
variable {Y Z W V T U : Ordinary.{u+1}} {q : Y ⟶ W} {r : Z ⟶ V}
    {y : W ⟶ Y} {z : V ⟶ Z} (hy : y ≫ q = 𝟙 _) (hz : z ≫ r = 𝟙 _)
    {i : Y ⟶ Z} {j : W ⟶ V} (h : IsPullback i q r j) (k : y ≫ i = j ≫ z)
include h k in
theorem singleton_change :
    ∃ n : (singleton hy).total ⟶ (singleton hz).total,
      IsPullback n (singleton hy).display (singleton hz).display i ∧
      (singleton hz).line n = ((singleton hy).line (𝟙 _)).post i := by
  apply (singleton hy).change (singleton hz) h
  intro b
  cases b
  · change (q ≫ y) ≫ i = i ≫ r ≫ z
    rw [Category.assoc, k, ← Category.assoc, ← h.w, Category.assoc]
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {p : T ⟶ Y} {s : U ⟶ Z} {m : T ⟶ U} {G : Composition s}
    (e : IsPullback m p s i) (hg : G.Lawful)
    {x : W ⟶ T} {a : V ⟶ U} (hx : x ≫ p = y) (ha : a ≫ s = z)
    {n : (singleton hy).total ⟶ (singleton hz).total}
include h e hg in
theorem codeLift_change (v : x ≫ m = j ≫ a)
    (w : n ≫ (singleton hz).display = (singleton hy).display ≫ i)
    (l : (singleton hz).line n = ((singleton hy).line (𝟙 _)).post i) :
    (codeLift hy (Composition.pull hg e) hx).atEnd true ≫ m =
      n ≫ (codeLift hz G ha).atEnd true := by
  apply Composition.transport_change e hg rfl
  · rw [← l, ← Along.line_pre, Category.comp_id]
  · rw [Category.assoc, v, ← Category.assoc, Category.assoc _ q, ← h.w,
      ← Category.assoc, ← w, Category.assoc, Category.assoc, Category.assoc]

end Recenter

namespace Flat
open Points StageFilling Recenter Mixed Vertical
variable {K : Presheaf.Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {x : δ (A.obj here) ⟶ B} (hx : x ≫ q = 𝟙 _) (l : x ≫ m = eval A)
    {i : space q ⟶ pullback (display p) (display p)}
    (e : IsPullback i (display q) (pairBase p) (box p))
    (w : i ≫ pullback.snd _ _ = change h)

abbrev diag (p : A ⟶ δ K) :=
  pullback.lift (𝟙 (space p)) (𝟙 (space p)) (rfl : 𝟙 _ ≫ display p = _)
theorem diag_over (p : A ⟶ δ K) : diag p ≫ pairBase p = 𝟙 _ := pullback.lift_fst _ _ _

include e w l hx in
theorem diag_box : introMap q x ≫ i = box p ≫ diag p := by
  apply pullback.hom_ext
  · erw [Category.assoc, e.w, ← Category.assoc, intro_over q hx, Category.id_comp,
      Category.assoc, diag_over, Category.comp_id]
  · erw [Category.assoc, w, introMap, change, box, Category.assoc, mapTrees_leaf,
      ← Category.assoc, ← raw.map_comp, l, raw_eval_id, Category.id_comp, Category.assoc,
      diag, pullback.lift_snd, Category.comp_id]

variable {t : C ⟶ δ (B.obj here)} {a : Bool → (δ (B.obj here) ⟶ C)}
    {c : Extension (box q) (source t a)} (D : Decoded hx c)
    (b : Extension i c.display)
    (recov : Composition.pull b.filled b.unit_square = Composition.pull Decoding.local_lawful c.decoded)

variable {hx}
abbrev centerCode (D : Decoded hx c) := raw.map D.reflPath ≫ inner c

theorem centerCode_over : centerCode D ≫ c.display = introMap q x :=
  boxed_point c.unit_square D.over

include l w e in
theorem diag_code :
    ∃ z : space p ⟶ b.space, z ≫ b.display = diag p ∧ centerCode D ≫ b.unit = box p ≫ z := by
  have v : (centerCode D ≫ b.unit) ≫ b.display = box p ≫ diag p := by
    rw [Category.assoc, b.unit_square.w, ← Category.assoc, centerCode_over, diag_box h hx l e w]
  obtain ⟨z, u, v⟩ := LocalLifting.lift (LocalLifting.leaf _) b.patch b.filled _ _ v
  exact ⟨z, v, u.symm⟩

end Flat
end SquareKit.Cubical.SmoothModes
