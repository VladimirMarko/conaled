import SquareKit.Internal.Cubical.SmoothExtendCode

/-! Restrict both coordinates of a local code. The comparison on total
spaces is forced by the base and decoder maps, even after a change of base. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.LocalCode
open CategoryTheory Limits IndexedTree
universe u
variable {B X Y W A D : Ordinary.{u}} {p : B ⟶ W} {q : Y ⟶ X} {r : A ⟶ D}
    {P : LocalOperations p} {Q : LocalOperations q} {R : LocalOperations r}
    (C : LocalCode P R) (F : LocalCode Q R) (i : X ⟶ W) (l : Y ⟶ B)

structure Restricts : Prop where
  square : IsPullback l q p i
  code : i ≫ C.code = F.code
  map : l ≫ C.map = F.map

namespace Restricts
variable {C F i l} (h : C.Restricts F i l)

include h in
theorem recover :
    Composition.pull P.lawful h.square = Q.comp ∧ P.patch.pull h.square = Q.patch := by
  let o := C.pre h.square
  exact ⟨o.recover.symm.trans ((Mixed.Decoding.comp_pull_eq o.square F.square R.lawful h.map h.code).trans F.recover),
    o.patches.symm.trans ((Mixed.Decoding.patch_pull_eq o.square F.square R.patch h.map h.code).trans F.patches)⟩

include h in
theorem trans {S T : Ordinary.{u}} {a : S ⟶ T} {U : LocalOperations a}
    {j : T ⟶ X} {m : S ⟶ Y} {G : LocalCode U R} (e : F.Restricts G j m) :
    C.Restricts G (j ≫ i) (m ≫ l) :=
  ⟨e.square.paste_horiz h.square,
    (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) h.code).trans e.code),
    (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) h.map).trans e.map)⟩

include h in
theorem pull {X' Y' W' T' : Ordinary.{u}}
    {i' : X' ⟶ W'} {q' : Y' ⟶ X'} {p' : T' ⟶ W'} {f : X' ⟶ X} {g : Y' ⟶ Y}
    {u : W' ⟶ W} {v : T' ⟶ B}
    (a : IsPullback g q' q f) (b : IsPullback v p' p u)
    (e : i' ≫ u = f ≫ i) :
    ∃ m : Y' ⟶ T', (C.pre b).Restricts (F.pre a) i' m ∧ m ≫ v = g ≫ l := by
  have c := a.paste_horiz h.square
  rw [← e] at c
  have r : (g ≫ l) ≫ p = (q' ≫ i') ≫ u := c.w.trans (Category.assoc _ _ _).symm
  let m := b.lift _ _ r
  have k : m ≫ v = g ≫ l := b.lift_fst _ _ _
  have t : m ≫ p' = q' ≫ i' := b.lift_snd _ _ _
  refine ⟨m, ⟨IsPullback.of_right (by rw [k]; exact c) t b, ?_, ?_⟩, k⟩
  · change i' ≫ u ≫ C.code = f ≫ F.code
    rw [← Category.assoc, e, Category.assoc, h.code]
  · change m ≫ v ≫ C.map = g ≫ F.map
    rw [← Category.assoc, k, Category.assoc, h.map]

include h in
theorem unique {m : Y ⟶ B} (t : C.Restricts F i m) : l = m :=
  C.square.hom_ext (h.map.trans t.map.symm) (h.square.w.trans t.square.w.symm)

variable {X' Y' W' T' : Ordinary.{u}}
    {i' : X' ⟶ W'} {q' : Y' ⟶ X'} {p' : T' ⟶ W'} {f : X' ⟶ X} {g : Y' ⟶ Y}
    {u : W' ⟶ W} {v : T' ⟶ B}
    (a : IsPullback g q' q f) (b : IsPullback v p' p u)
    (e : i' ≫ u = f ≫ i)

def reindex := (h.pull a b e).choose

theorem reindex_spec :
    (C.pre b).Restricts (F.pre a) i' (h.reindex a b e) ∧ h.reindex a b e ≫ v = g ≫ l :=
  (h.pull a b e).choose_spec

variable {X'' Y'' W'' T'' : Ordinary.{u}}
    {i'' : X'' ⟶ W''} {q'' : Y'' ⟶ X''} {p'' : T'' ⟶ W''} {f' : X'' ⟶ X'} {g' : Y'' ⟶ Y'}
    {u' : W'' ⟶ W'} {v' : T'' ⟶ T'}
    (a' : IsPullback g' q'' q' f') (b' : IsPullback v' p'' p' u')
    (e' : i'' ≫ u' = f' ≫ i')

theorem reindex_paste :
    (h.reindex_spec a b e).1.reindex a' b' e' =
      h.reindex (a'.paste_horiz a) (b'.paste_horiz b)
        (show i'' ≫ u' ≫ u = (f' ≫ f) ≫ i by rw [← Category.assoc, e', Category.assoc, e, Category.assoc]) := by
  have r := ((h.reindex_spec a b e).1.reindex_spec a' b' e').1
  apply Restricts.unique (h := show (C.pre (b'.paste_horiz b)).Restricts
    (F.pre (a'.paste_horiz a)) _ _ from ⟨r.square, ?_, ?_⟩)
  · exact (h.reindex_spec _ _ _).1
  · exact (congrArg (i'' ≫ ·) (Category.assoc u' u C.code)).trans
      (r.code.trans (Category.assoc f' f F.code).symm)
  · exact (congrArg (_ ≫ ·) (Category.assoc v' v C.map)).trans
      (r.map.trans (Category.assoc g' g F.map).symm)

theorem reindex_id :
    h.reindex (show IsPullback (𝟙 Y) q q (𝟙 X) from IsPullback.of_horiz_isIso ⟨by simp⟩)
      (show IsPullback (𝟙 B) p p (𝟙 W) from IsPullback.of_horiz_isIso ⟨by simp⟩)
      (show i ≫ 𝟙 W = 𝟙 X ≫ i by simp) = l := by
  have k := (h.reindex_spec (show IsPullback (𝟙 Y) q q (𝟙 X) from IsPullback.of_horiz_isIso ⟨by simp⟩)
    (show IsPullback (𝟙 B) p p (𝟙 W) from IsPullback.of_horiz_isIso ⟨by simp⟩)
    (show i ≫ 𝟙 W = 𝟙 X ≫ i by simp)).2
  exact (Category.comp_id _).symm.trans (k.trans (Category.id_comp _))

theorem term {S : Ordinary.{u}} (w : S ⟶ Y') :
    (w ≫ h.reindex a b e) ≫ (C.pre b).map = w ≫ (F.pre a).map :=
  (Category.assoc _ _ _).trans (congrArg (w ≫ ·) (h.reindex_spec a b e).1.map)
end Restricts
end SquareKit.Cubical.SmoothModes.LocalCode
