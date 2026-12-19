import SquareKit.Internal.Cubical.SmoothParameterElimination

/-! Change the ordinary parameter and use the induced classification
of the motive. Compare fresh runs in the original motive and decoder. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.SectionSpace.Dependent
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Decoding
universe u
variable {A B W M T U X D Y X' D' Y' M' : Ordinary.{u}} {i : A ⟶ B} {p : B ⟶ W}
    {a : D ⟶ X} {b : Y ⟶ X} {c : D ⟶ A} {d : Y ⟶ B} {r : X ⟶ W}
    {a' : D' ⟶ X'} {b' : Y' ⟶ X'} {c' : D' ⟶ A} {d' : Y' ⟶ B} {r' : X' ⟶ W}
    (e : IsPullback a c r (i ≫ p)) (k : IsPullback b d r p)
    (e' : IsPullback a' c' r' (i ≫ p)) (k' : IsPullback b' d' r' p)
    {f : X' ⟶ X} (o : f ≫ r = r')

abbrev induced := k.lift (b' ≫ f) d' (by rw [Category.assoc, o, k'.w])

theorem induced_base : induced k k' o ≫ b = b' ≫ f := k.lift_fst _ _ _
theorem induced_term : induced k k' o ≫ d = d' := k.lift_snd _ _ _

theorem leaf :
    induced e e' o ≫ pulledInput e k = pulledInput e' k' ≫ induced k k' o := by
  apply k.hom_ext
  · rw [Category.assoc, pulledInput_base, induced_base, Category.assoc, induced_base,
      ← Category.assoc, pulledInput_base]
  · rw [Category.assoc, pulledInput_leaf, ← Category.assoc, induced_term, Category.assoc,
      induced_term, pulledInput_leaf]

variable {X'' Y'' : Ordinary.{u}} {b'' : Y'' ⟶ X''} {d'' : Y'' ⟶ B} {r'' : X'' ⟶ W}
    (k'' : IsPullback b'' d'' r'' p) {g : X'' ⟶ X'} (u : g ≫ r' = r'')

theorem induced_paste :
    induced k' k'' u ≫ induced k k' o =
      induced k k'' (f := g ≫ f) (by rw [Category.assoc, o, u]) := by
  apply k.hom_ext
  · rw [Category.assoc, induced_base, ← Category.assoc, induced_base, Category.assoc, induced_base]
  · rw [Category.assoc, induced_term, induced_term, induced_term]

variable {e k} {q : M ⟶ Y} {t : T ⟶ U} {Q : LocalOperations q} {L : LocalOperations t}
    {V : Universal i p t} {C : LocalCode Q L} {z : D ⟶ M}
    (J : Dependent e k V C z) {q' : M' ⟶ Y'} {m : M' ⟶ M}
    (h : IsPullback m q' q (induced k k' o))

def branch := h.lift (induced e e' o ≫ z) (pulledInput e' k') (by
  have w : z ≫ q = pulledInput e k := by rw [← J.compute, Category.assoc, J.over, Category.comp_id]
  rw [Category.assoc, w, leaf])

theorem branch_over : J.branch e' k' o h ≫ q' = pulledInput e' k' := h.lift_snd _ _ _
theorem branch_map : J.branch e' k' o h ≫ m = induced e e' o ≫ z := h.lift_fst _ _ _

abbrev Changed := Dependent e' k' V (C.pre h) (J.branch e' k' o h)

theorem specialize : Nonempty (J.Changed e' k' o h) :=
  dependent e' k' V (C.pre h) _ (J.branch_over e' k' o h)

variable {e' k' o h} (R : J.Changed e' k' o h)

theorem natural : R.value ≫ m = induced k k' o ≫ J.value ∧
    R.run.result.value = induced k k' o ≫ J.run.result.value := by
  have a := J.run.natural R.run o (induced_base e e' o) (induced_term e e' o)
    (induced_base k k' o) (induced_term k k' o)
    (by rw [← Category.assoc, ← J.branch_map e' k' o h, Category.assoc]; rfl) rfl
  refine ⟨C.square.hom_ext ?_ ?_, a⟩
  · rw [Category.assoc, Category.assoc, J.read, ← a]
    exact R.read
  · rw [Category.assoc, h.w, ← Category.assoc, R.over, Category.id_comp, Category.assoc,
      J.over, Category.comp_id]

theorem apply_change {Z : Ordinary.{u}} {w : Z ⟶ X'} {y : Z ⟶ B} (l : w ≫ r' = y ≫ p) :
    R.applyAt l ≫ m = J.applyAt (f := w ≫ f) (y := y) (by rw [Category.assoc, o, l]) := by
  rw [applyAt, Category.assoc, (J.natural R).1, ← Category.assoc, applyAt]
  congr 1
  apply k.hom_ext
  · rw [Category.assoc, induced_base, ← Category.assoc, k'.lift_fst, k.lift_fst]
  · rw [Category.assoc, induced_term, k'.lift_snd, k.lift_snd]

variable {D'' M'' : Ordinary.{u}} {a'' : D'' ⟶ X''} {c'' : D'' ⟶ A}
    (e'' : IsPullback a'' c'' r'' (i ≫ p)) {q'' : M'' ⟶ Y''} {n : M'' ⟶ M'}
    (l : IsPullback n q'' q' (induced k' k'' u))

theorem paste (S : R.Changed e'' k'' u l)
    (W : J.Changed e'' k'' (f := g ≫ f) (by rw [Category.assoc, o, u])
      (show IsPullback (n ≫ m) q'' q _ by rw [← induced_paste k k' o k'' u]; exact l.paste_horiz h)) :
    S.value = W.value ∧ R.branch e'' k'' u l =
      J.branch e'' k'' (f := g ≫ f) (by rw [Category.assoc, o, u])
        (show IsPullback (n ≫ m) q'' q _ by rw [← induced_paste k k' o k'' u]; exact l.paste_horiz h) ∧
    S.run.result.value = W.run.result.value := by
  have w := l.paste_horiz h
  have v : S.value = W.value := by
    apply w.hom_ext
    · rw [← Category.assoc, (R.natural S).1, Category.assoc, (J.natural R).1,
        ← Category.assoc, (J.natural W).1, induced_paste k k' o k'' u]
    · rw [S.over, W.over]
  refine ⟨v, ?_, ?_⟩
  · exact S.compute.symm.trans ((congrArg (pulledInput e'' k'' ≫ ·) v).trans W.compute)
  · rw [(R.natural S).2, (J.natural R).2, ← Category.assoc,
      (J.natural W).2, induced_paste k k' o k'' u]

end SquareKit.Cubical.SmoothModes.SectionSpace.Dependent
