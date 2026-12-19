import SquareKit.Internal.Cubical.SmoothFlatPreservation

/-! Point contexts for a marked endpoint and a path to a variable endpoint.
Compare the projections and the constant-path diagonal under substitution. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat
universe u v

variable {K L : Context.{u}} {A B C D : Ordinary.{u}} {p : A ⟶ δ K} {q : B ⟶ δ (A.obj here)}
    {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}

structure Marked (p : A ⟶ δ K) (x : δ K ⟶ A) (q : B ⟶ δ (A.obj here)) (m : B ⟶ A)
    (a : Bool → (δ (A.obj here) ⟶ B)) : Prop where
  point : x ≫ p = 𝟙 _
  square : IsPullback m q p (delta (p.app here))
  over : ∀ j, a j ≫ q = 𝟙 _
  left : a false ≫ m = raw.map p ≫ x
  right : a true ≫ m = Flat.eval A

namespace Marked
variable (M : Marked p x q m a)

theorem exists_at (e : x ≫ p = 𝟙 _) (h : IsPullback m q p (delta (p.app here))) :
    ∃ a, Marked p x q m a := by
  obtain ⟨b, hb, l, r⟩ := Flat.match_arguments e h
  exact ⟨b, e, h, hb, l, r⟩

abbrev projection (p : A ⟶ δ K) (q : B ⟶ δ (A.obj here)) (a : Bool → (δ (A.obj here) ⟶ B)) :=
  (proj q a).app here ≫ p.app here

def reflPath := (Flat.diagonal M.point M.square M.over M.left M.right).choose
abbrev reflIndex := M.reflPath.app here

theorem refl_over : M.reflPath ≫ proj q a = raw.map x :=
  (Flat.diagonal M.point M.square M.over M.left M.right).choose_spec.1

theorem refl_line : Vertical.eval M.reflPath = Line.const (raw.map x ≫ a false) :=
  (Flat.diagonal M.point M.square M.over M.left M.right).choose_spec.2

theorem diagonal : M.reflIndex ≫ projection p q a = 𝟙 _ := by
  have e : M.reflIndex ≫ (proj q a).app here = x.app here := NatTrans.congr_app M.refl_over here
  erw [projection, ← Category.assoc, e]
  exact NatTrans.congr_app M.point here

variable {r : C ⟶ δ L} {t : D ⟶ δ (C.obj here)}
    {y : δ L ⟶ C} {n : D ⟶ C} {b : Bool → (δ (C.obj here) ⟶ D)}
    (N : Marked r y t n b) {f : A ⟶ C} {s : K ⟶ L}
    (h : IsPullback f p r (delta s)) (v : x ≫ f = delta s ≫ y)

include M N h v in
theorem change :
    ∃ g : B ⟶ D, IsPullback g q t (delta (f.app here)) ∧ g ≫ n = m ≫ f ∧
      ∀ j, a j ≫ g = delta (f.app here) ≫ b j := by
  have k : p.app here ≫ s = f.app here ≫ r.app here := (NatTrans.congr_app h.w here).symm
  have z : IsPullback (m ≫ f) q r (delta (f.app here) ≫ delta (r.app here)) := by
    have e := M.square.paste_horiz h
    have b : delta (p.app here) ≫ delta s = delta (f.app here) ≫ delta (r.app here) := congrArg delta k
    erw [b] at e
    exact e
  have a₀ : (m ≫ f) ≫ r = (q ≫ delta (f.app here)) ≫ delta (r.app here) := z.w.trans (Category.assoc _ _ _).symm
  let g := N.square.lift _ _ a₀
  have w : g ≫ n = m ≫ f := N.square.lift_fst _ _ _
  have u : g ≫ t = q ≫ delta (f.app here) := N.square.lift_snd _ _ _
  refine ⟨g, IsPullback.of_right (by rw [w]; exact z) u N.square, w, ?_⟩
  intro j
  apply N.square.hom_ext
  · rw [Category.assoc, w, ← Category.assoc, Category.assoc (delta _)]
    cases j
    · erw [M.left, N.left, Category.assoc, v, ← Category.assoc, ← Category.assoc,
        show raw.map p ≫ delta s = delta (f.app here) ≫ raw.map r from congrArg delta k]
      rfl
    · rw [M.right, N.right]
      exact (constantMode.adjunction.counit.naturality f).symm
  · rw [Category.assoc, u, ← Category.assoc, M.over, Category.id_comp, Category.assoc, N.over,
      Category.comp_id]


include M N h v in
theorem change_paths :
    ∃ (g : B ⟶ D) (u : IsPullback g q t (delta (f.app here)))
      (w : ∀ j, a j ≫ g = delta (f.app here) ≫ b j),
      let z := pathMap u.w w
      g ≫ n = m ≫ f ∧
      IsPullback (z.app here) (projection p q a) (projection r t b) s ∧
      M.reflPath ≫ z = delta s ≫ N.reflPath := by
  obtain ⟨g, u, e, w⟩ := M.change N h v
  refine ⟨g, u, w, e, ?_, ?_⟩
  · exact ((pathMap_square u w M.over N.over).app here).paste_vert (h.app here)
  · apply paths_ext
    · erw [Category.assoc, pathMap_over, ← Category.assoc, M.refl_over, Category.assoc, N.refl_over]
      exact (raw.map_comp x f).symm.trans (congrArg raw.map v)
    · rw [pathMap_eval, M.refl_line, eval_reindex, N.refl_line]
      have a₁ : raw.map x ≫ delta (f.app here) = delta s ≫ raw.map y :=
        (raw.map_comp x f).symm.trans (congrArg raw.map v)
      exact congrArg Line.const (show (raw.map x ≫ a false) ≫ g = delta s ≫ raw.map y ≫ b false by
        erw [Category.assoc, w, ← Category.assoc, a₁, Category.assoc])

include M in
theorem filled {F : Composition p} (hF : F.Lawful) :
    ∃ T : Composition (delta (projection p q a)), T.Lawful := by
  have u := Composition.pull_lawful hF M.square
  have c := (Pair.stagesAt (compose_lawful M.over u)).compose_lawful
  exact ⟨_, Composition.total_lawful c (Pair.stagesAt hF).compose_lawful⟩

include M in
theorem small (s : SmallFibers.{u, v} p) :
    SmallFibers.{u,v} (delta (projection p q a)) :=
  SmallFibers.comp (raw_small (Vertical.small_fibers (SmallFibers.pull s M.square))) (raw_small s)

end Marked
namespace Triple
variable {W A B C : Ordinary.{u}} {p : A ⟶ W} {q : B ⟶ δ (A.obj here)}
    {m : B ⟶ A} {x : δ (A.obj here) ⟶ B}
    (h : IsPullback m q p (raw.map p ≫ Flat.eval W))
    {r : C ⟶ δ (B.obj here)} {n : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x r n a) (e : x ≫ m = Flat.eval A)

abbrev projection (p : A ⟶ W) (q : B ⟶ δ (A.obj here)) (r : C ⟶ δ (B.obj here))
    (a : Bool → (δ (B.obj here) ⟶ C)) :=
  Marked.projection q r a ≫ p.app here

include h in
theorem generic (k : IsPullback n r q (delta (q.app here))) :
    ∃ x a, x ≫ m = Flat.eval A ∧ Marked q x r n a := by
  have w : Flat.eval A ≫ p = 𝟙 _ ≫ raw.map p ≫ Flat.eval W :=
    (constantMode.adjunction.counit.naturality p).symm.trans (Category.id_comp _).symm
  obtain ⟨a, M⟩ := Marked.exists_at (h.lift_snd _ _ w) k
  exact ⟨_, a, h.lift_fst _ _ w, M⟩

include h M in
theorem filled {F : Composition p} (hp : F.Lawful) :
    ∃ T : Composition (delta (projection p q r a)), T.Lawful := by
  obtain ⟨_, c⟩ := M.filled (Composition.pull_lawful hp h)
  exact ⟨_, Composition.total_lawful c (Pair.stagesAt hp).compose_lawful⟩

include h M in
theorem small (s : SmallFibers.{u,v} p) :
    SmallFibers.{u,v} (delta (projection p q r a)) :=
  SmallFibers.comp (M.small (SmallFibers.pull s h)) (show SmallFibers.{u,v} (raw.map p) from fun {_ I} w => s (X := here) (I := I) w)

theorem diagonal : M.reflIndex ≫ projection p q r a = p.app here := by
  erw [projection, ← Category.assoc, M.diagonal, Category.id_comp]

variable {V D E : Ordinary.{u}} {p' : D ⟶ V} {q' : E ⟶ δ (D.obj here)}
    {m' : E ⟶ D} {y : δ (D.obj here) ⟶ E}
    (h' : IsPullback m' q' p' (raw.map p' ≫ Flat.eval V))
    (e' : y ≫ m' = Flat.eval D) (hy : y ≫ q' = 𝟙 _)
    {f : A ⟶ D} {g : W ⟶ V} (k : IsPullback f p p' g)

include h h' k e e' hy in
theorem first_change (hx : x ≫ q = 𝟙 _) :
    ∃ i : B ⟶ E, IsPullback i q q' (delta (f.app here)) ∧
      i ≫ m' = m ≫ f ∧ x ≫ i = delta (f.app here) ≫ y := by
  have w : (raw.map p ≫ Flat.eval W) ≫ g = delta (f.app here) ≫ raw.map p' ≫ Flat.eval V := by
    have a : raw.map p ≫ raw.map g = raw.map f ≫ raw.map p' :=
      (raw.map_comp _ _).symm.trans ((congrArg raw.map k.w.symm).trans (raw.map_comp _ _))
    rw [Category.assoc, ← show raw.map g ≫ Flat.eval V = Flat.eval W ≫ g from
      constantMode.adjunction.counit.naturality g, ← Category.assoc, a, Category.assoc]
    rfl
  have u := h.paste_horiz k
  erw [w] at u
  have r : (m ≫ f) ≫ p' = (q ≫ delta (f.app here)) ≫ raw.map p' ≫ Flat.eval V :=
    u.w.trans (Category.assoc _ _ _).symm
  let i := h'.lift _ _ r
  have a : i ≫ m' = m ≫ f := h'.lift_fst _ _ _
  have b : i ≫ q' = q ≫ delta (f.app here) := h'.lift_snd _ _ _
  refine ⟨i, IsPullback.of_right (by rw [a]; exact u) b h', a, h'.hom_ext ?_ ?_⟩
  · rw [Category.assoc, a, ← Category.assoc, e, Category.assoc, e']
    exact (constantMode.adjunction.counit.naturality f).symm
  · rw [Category.assoc, b, ← Category.assoc, hx, Category.id_comp, Category.assoc, hy, Category.comp_id]

variable {F : Ordinary.{u}} {r' : F ⟶ δ (E.obj here)} {n' : F ⟶ E} {b : Bool → (δ (E.obj here) ⟶ F)}
    (N : Marked q' y r' n' b)

include h h' k e e' M N in
theorem change :
    ∃ (i : B ⟶ E) (j : C ⟶ F) (u : IsPullback j r r' (delta (i.app here)))
      (w : ∀ z, a z ≫ j = delta (i.app here) ≫ b z),
      let t := pathMap u.w w
      IsPullback i q q' (delta (f.app here)) ∧ i ≫ m' = m ≫ f ∧ j ≫ n' = n ≫ i ∧
      IsPullback (t.app here) (projection p q r a) (projection p' q' r' b) (g.app here) ∧
      M.reflIndex ≫ t.app here = f.app here ≫ N.reflIndex := by
  obtain ⟨i, l, y, z⟩ := first_change h e h' e' N.point k M.point
  obtain ⟨j, u, w, a₁, a₂, a₃⟩ := M.change_paths N l z
  exact ⟨i, j, u, w, l, y, a₁, a₂.paste_vert (k.app here), NatTrans.congr_app a₃ here⟩

end Triple
end SquareKit.Cubical.SmoothModes.Crisp
