import SquareKit.Internal.Cubical.SmoothRecenter
import SquareKit.Internal.Cubical.SmoothInverseExtension
import SquareKit.Internal.Cubical.SmoothFlatChange
import SquareKit.Internal.Cubical.SmoothExchangeTerm
import SquareKit.Internal.Cubical.SmoothReflectDisplay

/-! The right match of Code at a fixed crisp point. The branch lives
over the generic leaf, with the second argument given by evaluation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Recenter Mixed
universe u

theorem path_over {A B W V : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ V}
    {a : Bool → (W ⟶ A)} {b : Bool → (B ⟶ B)}
    {m : A ⟶ B} {s : W ⟶ V} {i : W ⟶ B}
    (h : IsPullback m p q s) (ha : ∀ j, a j ≫ p = 𝟙 _)
    (e : Along q q b) (k : ∀ j, a j ≫ m = i ≫ b j) :
    ∃ n : paths p a ⟶ e.total, IsPullback n (proj p a) e.display i ∧
      e.line n = (Vertical.eval (𝟙 _)).post m := by
  have d : Along p (𝟙 W) a := ⟨ha⟩
  obtain ⟨f, l, r⟩ := d.sections
  obtain ⟨g, t, w⟩ := d.change e h k
  refine ⟨f ≫ g, ?_, ?_⟩
  · simpa only [Category.id_comp] using l.paste_horiz t
  · rw [e.line_pre, w, ← r]
    exact congrArg (fun J => Line.post J m) ((d.line_pre (𝟙 _) f).symm.trans
      (congrArg d.line (Category.comp_id _)))

section
variable {K : Presheaf.Context.{u}} {A B : Ordinary.{u}} {p : A ⟶ δ K}
    {x : δ K ⟶ A} (hx : x ≫ p = 𝟙 _)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {a : Bool → (δ (A.obj here) ⟶ B)} (ha : ∀ j, a j ≫ q = 𝟙 _)
    (l : a false ≫ m = raw.map p ≫ x) (r : a true ≫ m = eval A)

include l r in
theorem match_ends (j : Bool) :
    introEnds q a j ≫ change h = box p ≫ Recenter.ends (display p) (introMap p x) j := by
  unfold introEnds introMap change box
  erw [Category.assoc, mapTrees_leaf, ← Category.assoc, ← raw.map_comp]
  cases j
  · erw [l, raw.map_comp]
    change (raw.map p ≫ raw.map x) ≫ includeLeaf (raw.map p) =
      includeLeaf (raw.map p) ≫ baseMap (raw.map p) ≫ raw.map x ≫ includeLeaf (raw.map p)
    rw [← Category.assoc (includeLeaf _), leaf_over, Category.assoc]
  · erw [r]
    change raw.map (eval A) ≫ box p = box p ≫ 𝟙 _
    have e : raw.map (eval A) = 𝟙 _ := congrArg delta (show (eval A).app here = 𝟙 _ from
      constantMode.adjunction.right_triangle_components A |> fun w => by
        erw [constant_unit, Category.id_comp] at w
        exact w)
    erw [e]; exact (Category.id_comp _).trans (Category.comp_id _).symm

include l r ha in
theorem match_target :
    ∃ n : paths (display q) (introEnds q a) ⟶ (singleton (intro_over p hx)).total,
      IsPullback n (target q a) (singleton (intro_over p hx)).display (box p) ∧
      (singleton (intro_over p hx)).line n = (Vertical.eval (𝟙 _)).post (change h) :=
  path_over (square h) (fun j => intro_over q (ha j)) _ (match_ends h l r)

variable {f : space (proj q a) ⟶ paths (display q) (introEnds q a)}
    (v : VerticalInverse (source q a) (target q a) f)

section
variable {T : Ordinary.{u}} {t : T ⟶ space p} {j : space (proj q a) ⟶ T}
    (c : IsPullback j (source q a) t (box p))

include ha l r c in
theorem match_inverse (P : LocalOperations p) (U : LocalOperations t) :
    ∃ (n : paths (display q) (introEnds q a) ⟶ (singleton (intro_over p hx)).total)
      (g : T ⟶ (singleton (intro_over p hx)).total)
      (w : VerticalInverse t (singleton (intro_over p hx)).display g),
      IsPullback n (target q a) (singleton (intro_over p hx)).display (box p) ∧
      (singleton (intro_over p hx)).line n = (Vertical.eval (𝟙 _)).post (change h) ∧
      w.Restricts v j n := by
  obtain ⟨n, s, u⟩ := match_target hx h ha l r
  let e := singleton (intro_over p hx)
  let Q : LocalOperations e.display :=
    ⟨_, e.lawful (filled P.lawful), e.patch (patch p) (filled P.lawful)⟩
  obtain ⟨g, w, o⟩ := LocalLifting.extend_inverse (LocalLifting.leaf _) c s U Q v
  exact ⟨n, g, w, s, u, o⟩
end

include h hx in
theorem match_arguments :
    ∃ a : Bool → (δ (A.obj here) ⟶ B), (∀ j, a j ≫ q = 𝟙 _) ∧
      a false ≫ m = raw.map p ≫ x ∧ a true ≫ m = eval A := by
  have u : (raw.map p ≫ x) ≫ p = 𝟙 _ ≫ delta (p.app here) := by
    erw [Category.assoc, hx, Category.comp_id]
  have w : eval A ≫ p = 𝟙 _ ≫ delta (p.app here) :=
    (eval_over p).trans (Category.id_comp _).symm
  refine ⟨Bool.rec (h.lift _ _ u) (h.lift _ _ w), ?_, h.lift_fst _ _ _, h.lift_fst _ _ _⟩
  intro j
  cases j
  · exact h.lift_snd _ _ _
  · exact h.lift_snd _ _ _

include h hx l r ha in
theorem diagonal :
    ∃ z : δ K ⟶ paths q a, z ≫ proj q a = raw.map x ∧
      Vertical.eval z = Line.const (raw.map x ≫ a false) := by
  have same : raw.map x ≫ a false = raw.map x ≫ a true := by
    apply h.hom_ext
    · erw [Category.assoc, l, Category.assoc (raw.map x) (a true), r, ← Category.assoc,
        ← raw.map_comp, hx, raw.map_id, Category.id_comp]
      exact (raw_eval x).symm
    · erw [Category.assoc, ha, Category.assoc, ha]
  have u : (Line.const (raw.map x ≫ a false)).Above q (Line.const (raw.map x)) := by
    intro Z I b t
    exact congrArg (fun g => atLabel g b)
      (show (raw.map x ≫ a false) ≫ q = raw.map x by erw [Category.assoc, ha, Category.comp_id])
  have e (j) : (Line.const (raw.map x ≫ a false)).atEnd j = raw.map x ≫ a j := by
    cases j
    · rfl
    · exact same
  exact ⟨abstractPath _ _ u e, rfl, eval_abstractPath _ _ u e⟩

theorem boxed_point {T : Ordinary.{u}} {t : T ⟶ space p} {j : space (proj q a) ⟶ T}
    (c : IsPullback j (source q a) t (box p)) {z : δ K ⟶ paths q a}
    (e : z ≫ proj q a = raw.map x) :
    (introMap (proj q a) z ≫ j) ≫ t = introMap p x := by
  erw [Category.assoc, c.w, ← Category.assoc]
  have w : introMap (proj q a) z ≫ source q a = raw.map x := by
    erw [introMap, box, source, display, Category.assoc, leaf_over, ← raw.map_comp, e]
    rfl
  rw [w]
  rfl

end

section
variable {K : Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {x : δ K ⟶ A} (hx : x ≫ p = 𝟙 _)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))
    {a : Bool → (δ (A.obj here) ⟶ B)} (ha : ∀ j, a j ≫ q = 𝟙 _)
    (l : a false ≫ m = raw.map p ≫ x) (r : a true ≫ m = eval A)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)

include h ha P s in
theorem match_code :
    ∃ c : Extension (box p) (source q a),
      Composition.pull c.filled c.unit_square = (sourceOps ha (P.pull h).lawful).comp ∧
      c.patch.pull c.unit_square = (sourceOps ha (P.pull h).lawful).patch := by
  let U := sourceOps ha (P.pull h).lawful
  have small : SmallFibers.{u+1,u} (source q a) :=
    Flat.small (small_fibers (SmallFibers.pull s h))
  obtain ⟨c, v, w⟩ := extend_display (LocalLifting.leaf (raw.map p)) small U.patch U.lawful
  exact ⟨c, c.recover_comp.trans v, c.recover_patch.trans w⟩

variable (c : Extension (box p) (source q a))

/-- Family has two ordinary patterns. The branch sees the crisp point
and the crisp path before either of the two leaf inclusions. -/
abbrev inner := box (proj q a) ≫ c.unit

theorem inner_lifting : LocalLifting (inner c) :=
  LocalLifting.comp (LocalLifting.leaf _) (c.lifting (LocalLifting.leaf _))

variable {M : Ordinary.{u+1}} {d : M ⟶ raw.obj (paths q a)}
    (D : LocalOperations d) (sd : SmallFibers.{u+1,u} d)

include D sd in
theorem match_family :
    ∃ b : Extension (inner c) d,
      Composition.pull b.filled b.unit_square = D.comp ∧
      b.patch.pull b.unit_square = D.patch := by
  obtain ⟨b, v, w⟩ := extend_display (inner_lifting c) sd D.patch D.lawful
  exact ⟨b, b.recover_comp.trans v, b.recover_patch.trans w⟩

variable {f : space (proj q a) ⟶ paths (display q) (introEnds q a)}
    (v : VerticalInverse (source q a) (target q a) f)

include P hx h ha l r v in
theorem match_induction (b : Extension (inner c) d)
    {z : δ K ⟶ paths q a} (e : z ≫ proj q a = raw.map x)
    {datum : δ K ⟶ M} (w : datum ≫ d = raw.map z) :
    Nonempty (Induction (Composition.pull Decoding.local_lawful b.decoded)
      (raw.map z ≫ inner c) (c.display ≫ display p) (datum ≫ b.unit)) := by
  obtain ⟨_, _, t, _, _, _⟩ := match_inverse hx h ha l r v c.unit_square P
    ⟨_, c.filled, c.patch⟩
  refine of_fiber c.filled (filled P.lawful) (intro_over p hx) t b.filled
    (boxed_point c.unit_square e) ?_
  erw [Category.assoc, b.unit_square.w, ← Category.assoc, w]

/- In the coordinates of the crisp motive, choose the reflexive path
before seeing either the motive or its datum. -/
include hx h ha l r P v c in
theorem based_induction :
    ∃ z : δ K ⟶ paths q a, z ≫ proj q a = raw.map x ∧
      Vertical.eval z = Line.const (raw.map x ≫ a false) ∧
      ∀ {M : Ordinary.{u+1}} {d : M ⟶ raw.obj (paths q a)}, LocalOperations d →
        SmallFibers.{u+1,u} d → ∀ datum : δ K ⟶ M, datum ≫ d = raw.map z →
        ∃ j : raw.obj (paths q a) ⟶ M, j ≫ d = 𝟙 _ ∧
          Witness.Joined d (raw.map z) (raw.map z ≫ j) datum := by
  obtain ⟨z, e, t⟩ := Flat.diagonal hx h ha l r
  refine ⟨z, e, t, ?_⟩
  intro M d D sd datum w
  obtain ⟨b, _, _⟩ := match_family c D sd
  obtain ⟨I⟩ := match_induction hx h ha l r P c v b e w
  obtain ⟨j, B, o, _, v, g, u, _⟩ := I.read b.filled b.unit_square rfl w rfl
  exact ⟨j, o, B, v, g, u⟩

end

section
variable {K : Presheaf.Context.{u+1}} {A B C : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here))) (P : LocalOperations p)

abbrev pairBase (p : A ⟶ δ K) := pullback.fst (display p) (display p)

theorem first_square :
    ∃ i : space q ⟶ pullback (display p) (display p),
      IsPullback i (display q) (pairBase p) (box p) ∧
      i ≫ pullback.snd _ _ = change h := by
  let t := (IsPullback.of_hasPullback (display p) (display p)).flip
  have e : change h ≫ display p = (display q ≫ box p) ≫ display p := by
    exact (square h).w.trans ((congrArg (display q ≫ ·) (leaf_over (raw.map p)).symm).trans (Category.assoc _ _ _).symm)
  refine ⟨t.lift _ _ e, IsPullback.of_right ?_ (t.lift_snd _ _ _) t, t.lift_fst _ _ _⟩
  erw [t.lift_fst, box, display, leaf_over]
  exact square h

variable {u' : C ⟶ δ (B.obj here)} {a : Bool → (δ (B.obj here) ⟶ C)}
    (c : Extension (box q) (source u' a))

include P in
/-- Match the first argument of Code after constructing its branch
over the generic crisp first argument. Recover both operations on that branch. -/
theorem outer_code :
    ∃ (i : space q ⟶ pullback (display p) (display p)) (b : Extension i c.display),
      IsPullback i (display q) (pairBase p) (box p) ∧
      i ≫ pullback.snd _ _ = change h ∧
      Composition.pull b.filled b.unit_square = Composition.pull Decoding.local_lawful c.decoded ∧
      b.patch.pull b.unit_square = c.patch := by
  obtain ⟨i, e, w⟩ := first_square h
  have f := Composition.pull_lawful (filled P.lawful)
    (IsPullback.of_hasPullback (display p) (display p)).flip
  have g : LocalLifting i := LocalLifting.base_change (LocalLifting.leaf _) e f
  obtain ⟨b, v, t⟩ := extend_display g c.small c.patch c.filled
  exact ⟨i, b, e, w, b.recover_comp.trans v, b.recover_patch.trans t⟩

end
end SquareKit.Cubical.SmoothModes.Flat
