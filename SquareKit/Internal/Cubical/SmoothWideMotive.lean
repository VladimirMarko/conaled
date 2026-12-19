import SquareKit.Internal.Cubical.SmoothWideElimination

/-! Read a Flat elimination in the supplied family, retaining the
run in the decoder and both coordinates of the classifying square. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling SectionSpace Mixed Decoding
universe u v
variable {K L H : Presheaf.Context.{u}} {A B C M T U : Ordinary.{u}}
    {p : A ⟶ δ K} {r : B ⟶ δ L} {s : C ⟶ δ H}
    {q : M ⟶ Flat.space p} {d : T ⟶ U} {Q : LocalOperations q} {D : LocalOperations d}
    (V : Universal (box p) (Flat.display p) d) (a : LocalCode Q D) (z : raw.obj A ⟶ M)

structure Elimination where
  run : AtBase V a.code (z ≫ a.map)
  value : Flat.space p ⟶ M
  over : value ≫ q = 𝟙 _
  read : value ≫ a.map = run.result.value
  compute : box p ≫ value = z

theorem eliminate (e : z ≫ q = box p) : Nonempty (Elimination V a z) := by
  have b : (z ≫ a.map) ≫ d = box p ≫ a.code := by
    rw [Category.assoc, a.square.w, ← Category.assoc, e]
  obtain ⟨J⟩ := on_base V b
  have l : J.result.value ≫ d = 𝟙 _ ≫ a.code :=
    (Run.output _ _ _ J).trans (Category.id_comp _).symm
  have i := a.square.lift_fst _ _ l
  have j := a.square.lift_snd _ _ l
  refine ⟨⟨J, _, j, i, a.square.hom_ext ?_ ?_⟩⟩
  · rw [Category.assoc, i, at_leaf V J]
  · rw [Category.assoc, j, Category.comp_id, e]

namespace Elimination
variable {V a z} (J : Elimination V a z)
    {m : B ⟶ A} {k : L ⟶ K} (h : IsPullback m r p (delta k))
    {M' : Ordinary.{u}} {q' : M' ⟶ Flat.space r} {f : M' ⟶ M}
    (t : IsPullback f q' q (change h))

structure AtChange where
  branch : raw.obj B ⟶ M'
  above : branch ≫ q' = box r
  label : branch ≫ f = raw.map m ≫ z
  run : Changed h V (θ := a.code) (z := z ≫ a.map)
  value : Flat.space r ⟶ M'
  over : value ≫ q' = 𝟙 _
  restrict : value ≫ f = change h ≫ J.value
  read : value ≫ (a.pre t).map = run.result.value
  compute : box r ≫ value = branch

theorem specialize : Nonempty (J.AtChange h t) := by
  obtain ⟨R, l, b⟩ := Flat.specialize h V J.run
  have e : (change h ≫ J.value) ≫ q = 𝟙 _ ≫ change h := by
    rw [Category.assoc, J.over, Category.comp_id, Category.id_comp]
  have w : (raw.map m ≫ z) ≫ q = box r ≫ change h := by
    rw [← J.compute, ← Category.assoc, ← onMap_box h.w, Category.assoc, Category.assoc,
      J.over, Category.comp_id]
    rfl
  have i := t.lift_fst _ _ e
  have j := t.lift_snd _ _ e
  refine ⟨⟨_, t.lift_snd _ _ w, t.lift_fst _ _ w, R, _, j, i, ?_, t.hom_ext ?_ ?_⟩⟩
  · change _ ≫ f ≫ a.map = _
    rw [← Category.assoc, i, Category.assoc, J.read, l]
  · erw [Category.assoc, i, t.lift_fst, ← Category.assoc, onMap_box h.w, Category.assoc, J.compute]
  · rw [Category.assoc, j, Category.comp_id, t.lift_snd]

variable {h t J} (R : J.AtChange h t) {n : C ⟶ B} {l : H ⟶ L} (g : IsPullback n s r (delta l))
    {M'' : Ordinary.{u}} {q'' : M'' ⟶ Flat.space s} {b : M'' ⟶ M'}
    (w : IsPullback b q'' q' (change g))

theorem paste (S : J.AtChange (composite g h)
    (show IsPullback (b ≫ f) q'' q (change (composite g h)) from by
      rw [change_comp g h]; exact w.paste_horiz t)) :
    S.value ≫ b = change g ≫ R.value ∧ S.branch ≫ b = raw.map n ≫ R.branch ∧
    S.run.result.value = change g ≫ R.run.result.value := by
  refine ⟨t.hom_ext ?_ ?_, t.hom_ext ?_ ?_, paste_specialize h V g R.run S.run⟩
  · rw [Category.assoc, S.restrict, change_comp g h, Category.assoc, Category.assoc, R.restrict]
  · rw [Category.assoc, w.w, ← Category.assoc, S.over, Category.id_comp,
      Category.assoc, R.over, Category.comp_id]
  · rw [Category.assoc, S.label, raw.map_comp, Category.assoc, Category.assoc, R.label]
  · erw [Category.assoc, w.w, ← Category.assoc, S.above, onMap_box g.w, Category.assoc, R.above]

end Elimination

section
variable {I : Presheaf.Context.{max (u+1) v}} {X : Ordinary.{max (u+1) v}}
    {i : X ⟶ δ I} (P : LocalOperations i)

include P in
theorem eliminate_family :
    ∃ W : Universal (box i) (Flat.display i) (raise.{u+1,v}.map localMap.{u}),
      ∀ {Y : Ordinary.{max (u+1) v}} {j : Y ⟶ Flat.space i}
        (b : SmallFibers.{max (u+1) v,u} j) (L₀ : LocalOperations j)
        (y : raw.obj X ⟶ Y), y ≫ j = box i →
        Nonempty (Elimination W (Wide.localFamily.{u,v} b L₀) y) := by
  obtain ⟨W⟩ := eliminate_wide.{u,v} P
  exact ⟨W, fun b L₀ y e => eliminate W _ y e⟩

end
end SquareKit.Cubical.SmoothModes.Flat
