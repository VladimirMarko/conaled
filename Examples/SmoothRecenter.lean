import Examples.SmoothExchangeSource
import SquareKit.Internal.Cubical.SmoothSingletonMatch
import SquareKit.Internal.Cubical.SmoothRecenter
import SquareKit.Internal.Cubical.SmoothCodePath
import SquareKit.Internal.Cubical.SmoothExchangeTerm

/-! Use an arbitrary loop as the distinguished point of the singleton.
The computation path is in the fiber at that loop. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothRecenter
open CategoryTheory SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points Recenter
universe u
variable {W Y D : Ordinary.{u}} {q : Y ⟶ W} {y : W ⟶ Y}
    {Q : Composition q} (hq : Q.Lawful) (hy : y ≫ q = 𝟙 _)

theorem loop_point (L : Line W Y) (a : L.Above q (Line.const (𝟙 _)))
    (s : L.atEnd false = y) (t : L.atEnd true = y) :
    ∃ b : W ⟶ (singleton hy).total, b ≫ (singleton hy).display = y ∧
      (singleton hy).line b = L := by
  apply (singleton hy).line_exists
  · rw [hy]; exact a
  · intro j
    cases j
    · change L.atEnd false = y ≫ q ≫ y
      rw [← Category.assoc, hy, Category.id_comp, s]
    · exact t.trans (Category.comp_id _).symm

include hq in
theorem at_loop {d : D ⟶ (singleton hy).total} {G : Composition d}
    (hg : G.Lawful) {b : W ⟶ (singleton hy).total} (h : b ≫ (singleton hy).display = y)
    {z : W ⟶ D} (e : z ≫ d = b) :
    Nonempty (Induction G b ((singleton hy).display ≫ q) z) :=
  of_fiber ((singleton hy).lawful hq) hq hy (VerticalInverse.refl _) hg h e

section
variable {K : Context.{u}} {A T : Ordinary.{u}} {p : A ⟶ δ K} {x : δ K ⟶ A}
    (P : LocalOperations p) (hx : x ≫ p = 𝟙 _)
    {a : T ⟶ Flat.space p} {F : Composition a} {d : D ⟶ T} {G : Composition d}
    {point : δ K ⟶ T} {z : δ K ⟶ D}

include P in
theorem at_box (ha : F.Lawful) (hg : G.Lawful)
    {f : T ⟶ (singleton (Flat.intro_over p hx)).total}
    (v : VerticalInverse a (singleton (Flat.intro_over p hx)).display f)
    (h : point ≫ a = Flat.introMap p x) (e : z ≫ d = point) :
    Nonempty (Induction G point (a ≫ Flat.display p) z) :=
  of_fiber ha (Flat.filled P.lawful) (Flat.intro_over p hx) v hg h e

theorem twice (I : Induction G point (a ≫ Flat.display p) z)
    {J M : Context.{u}} (k : J ⟶ K) (m : M ⟶ J) :
    ((I.beta.reindex (StageFilling.delta k)).reindex (StageFilling.delta m)).atEnd false =
      (StageFilling.delta (m ≫ k) ≫ point) ≫ I.lift.atEnd true ∧
    ((I.beta.reindex (StageFilling.delta k)).reindex (StageFilling.delta m)).atEnd true =
      StageFilling.delta (m ≫ k) ≫ z :=
  (I.compute (StageFilling.delta (m ≫ k))).2

end
open Limits Flat Mixed Decoding StageFilling Vertical

section
variable {K : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {x : δ K ⟶ A} (hx : x ≫ p = 𝟙 _)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {a : Bool → (δ (A.obj here) ⟶ B)} (ha : ∀ j, a j ≫ q = 𝟙 _)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)

def exchange :=
  Pair.instanceAt (h.paste_horiz (classifyLocal s P).square) ha Pair.localRule

theorem closed_action :
    let u := h.paste_horiz (classifyLocal s P).square
    EquivalenceSpace.Represents (source (Pair.display localMap) (Pair.ends localMap))
      (target (Pair.display localMap) (Pair.ends localMap))
      (delta (Pair.classify localMap u ha))
      (Pair.readCurried localMap (Pair.unpack localMap SmoothExchangeSource.closed)
        (delta (Pair.classify localMap u ha))) (source q a) (target q a)
      (exchange h ha P s).forward (Pair.left u ha) (Pair.right u ha) := by
  rw [SmoothExchangeSource.closed_eq]
  exact Pair.represents _ ha Pair.localRule _ SmoothExchangeSource.represented

include hx h P s in
theorem generic :
    ∃ a : Bool → (δ (A.obj here) ⟶ B), (∀ j, a j ≫ q = 𝟙 _) ∧
      a false ≫ m = raw.map p ≫ x ∧ a true ≫ m = Flat.eval A ∧
      ∃ z : δ K ⟶ paths q a, z ≫ proj q a = raw.map x ∧
        Vertical.eval z = Line.const (raw.map x ≫ a false) ∧
        ∀ {M : Ordinary.{u+1}} {d : M ⟶ raw.obj (paths q a)}, LocalOperations d →
          SmallFibers.{u+1,u} d → ∀ datum : δ K ⟶ M, datum ≫ d = raw.map z →
          ∃ j : raw.obj (paths q a) ⟶ M, j ≫ d = 𝟙 _ ∧
            Witness.Joined d (raw.map z) (raw.map z ≫ j) datum := by
  obtain ⟨a, ha, u, v⟩ := match_arguments hx h
  obtain ⟨c, _, _⟩ := match_code h ha P s
  exact ⟨a, ha, u, v, based_induction hx h ha u v P c (exchange h ha P s).inverse⟩

include h P s in
theorem both_arguments {C : Ordinary.{u+1}} {t : C ⟶ δ (B.obj here)} {n : C ⟶ B}
    (k : IsPullback n t q (delta (q.app here))) :
    ∃ (y : δ (A.obj here) ⟶ B) (e : Bool → (δ (B.obj here) ⟶ C))
      (c : Extension (Flat.box q) (source t e))
      (i : Flat.space q ⟶ pullback (Flat.display p) (Flat.display p))
      (b : Extension i c.display),
      y ≫ m = Flat.eval A ∧ y ≫ q = 𝟙 _ ∧
      e false ≫ n = raw.map q ≫ y ∧ e true ≫ n = Flat.eval B ∧
      IsPullback i (Flat.display q) (pairBase p) (Flat.box p) ∧
      i ≫ pullback.snd _ _ = Flat.change h ∧
      IsPullback (c.unit ≫ b.unit) (source t e) b.display (Flat.box q ≫ i) := by
  have w : Flat.eval A ≫ p = 𝟙 _ ≫ delta (p.app here) :=
    (Flat.eval_over p).trans (Category.id_comp _).symm
  obtain ⟨e, u, l, r⟩ := match_arguments (h.lift_snd _ _ w) k
  obtain ⟨c, _, _⟩ := match_code k u (P.pull h) (SmallFibers.pull s h)
  obtain ⟨i, b, t, g, _, _⟩ := outer_code h P c
  exact ⟨_, e, c, i, b, h.lift_fst _ _ w, h.lift_snd _ _ w, l, r, t, g,
    c.unit_square.paste_horiz b.unit_square⟩

example := generic hx (IsPullback.of_hasPullback p (delta (p.app here))) P s

end
end Examples.SmoothRecenter
