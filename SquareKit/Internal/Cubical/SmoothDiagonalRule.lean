import SquareKit.Internal.Cubical.SmoothCrispLine

/-! Bind a crisp motive on a dependent context and a datum on its diagonal.
Specialization preserves the chosen section and the whole computation line. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace
universe u
variable {K A X L B Y : Context.{u}}
    {p : A ⟶ K} {q : B ⟶ L} {m : B ⟶ A} {s : L ⟶ K}
    {r : X ⟶ A} {t : Y ⟶ B} {n : Y ⟶ X}
    {x : A ⟶ X} {y : B ⟶ Y} {U M : Ordinary.{u}}
    {d : M ⟶ U} {i : δ A ⟶ U}

theorem applyAt_ext (e : IsPullback m q p s)
    {z z' : L ⟶ (space (delta p) i d).left.obj here}
    (v : z ≫ parameter p i d = s) (w : z' ≫ parameter p i d = s)
    (l : applyAt e z v = applyAt e z' w) : z = z' := by
  have h := atSquare_ext (constant_square e).flip (over z v) (over z' w) l
  have a := NatTrans.congr_app h here
  have k (j : L ⟶ (space (delta p) i d).left.obj here) :
      (delta j ≫ Flat.eval _).app here = j := by
    change j ≫ (Flat.eval _).app here = j
    have u : (Flat.eval (space (delta p) i d).left).app here = 𝟙 _ :=
      constantMode.adjunction.right_triangle_components _ |> fun w => by
        erw [constant_unit, Category.id_comp] at w
        exact w
    erw [u, Category.comp_id]
  rw [k, k] at a
  exact a

def argumentEquiv (e : IsPullback m q p s) (i : δ A ⟶ U) (d : M ⟶ U) :
    {z : L ⟶ (space (delta p) i d).left.obj here // z ≫ parameter p i d = s} ≃
      {a : δ B ⟶ M // a ≫ d = delta m ≫ i} := by
  refine Equiv.ofBijective (fun z => ⟨applyAt e z.val z.property, applyAt_over _ _ _⟩) ⟨?_, ?_⟩
  · intro x y eq
    exact Subtype.ext (applyAt_ext e x.property y.property (congrArg Subtype.val eq))
  · intro z
    obtain ⟨v, w, l⟩ := applyAt_exists e z.val z.property
    exact ⟨⟨v, w⟩, Subtype.ext l⟩

namespace Diagonal
variable (p : A ⟶ K) (r : X ⟶ A) (x : A ⟶ X) (hx : x ≫ r = 𝟙 _)
    (U : Ordinary.{u}) (d : M ⟶ U)

abbrev motives := parameter (r ≫ p) (toUnit _) (toUnit U)
abbrev first := pullback.snd p (motives p r U)
abbrev forget := pullback.fst p (motives p r U)
abbrev rest := pullback.snd r (forget p r U)
abbrev path := pullback.fst r (forget p r U)
abbrev point :=
  pullback.lift (forget p r U ≫ x) (𝟙 _) (show (forget p r U ≫ x) ≫ r = 𝟙 _ ≫ forget p r U by
    rw [Category.assoc, hx, Category.comp_id, Category.id_comp])

theorem point_over : point p r x hx U ≫ rest p r U = 𝟙 _ := pullback.lift_snd _ _ _
theorem point_map : point p r x hx U ≫ path p r U = forget p r U ≫ x := pullback.lift_fst _ _ _

theorem square : IsPullback (path p r U) (rest p r U ≫ first p r U) (r ≫ p) (motives p r U) :=
  (IsPullback.of_hasPullback r (forget p r U)).paste_vert (IsPullback.of_hasPullback p (motives p r U))

def motive : δ (pullback r (forget p r U)) ⟶ U :=
  applyAt (square p r U) (i := toUnit _) (q := toUnit U) (𝟙 _) (Category.id_comp _)

abbrev datumCode := delta (point p r x hx U) ≫ motive p r U
abbrev branches := parameter (first p r U) (datumCode p r x hx U) d

abbrev last := pullback.snd (first p r U) (branches p r x hx U d)
abbrev toFirst := pullback.fst (first p r U) (branches p r x hx U d)
abbrev finalPath := pullback.fst (rest p r U) (toFirst p r x hx U d)
abbrev finalRest := pullback.snd (rest p r U) (toFirst p r x hx U d)

abbrev finalPoint :=
  pullback.lift (toFirst p r x hx U d ≫ point p r x hx U) (𝟙 _)
    (show (toFirst p r x hx U d ≫ point p r x hx U) ≫ rest p r U = 𝟙 _ ≫ toFirst p r x hx U d
      by rw [Category.assoc, point_over, Category.comp_id, Category.id_comp])

def family := delta (finalPath p r x hx U d) ≫ motive p r U

def datum := applyAt (IsPullback.of_hasPullback (first p r U) (branches p r x hx U d))
  (i := datumCode p r x hx U) (q := d) (𝟙 _) (Category.id_comp _)

theorem datum_over :
    datum p r x hx U d ≫ d = delta (finalPoint p r x hx U d) ≫ family p r x hx U d := by
  have e : datum p r x hx U d ≫ d = delta (toFirst p r x hx U d) ≫ datumCode p r x hx U :=
    applyAt_over (IsPullback.of_hasPullback (first p r U) (branches p r x hx U d))
      (i := datumCode p r x hx U) (q := d) (𝟙 _) (Category.id_comp _)
  have a : finalPoint p r x hx U d ≫ finalPath p r x hx U d =
      toFirst p r x hx U d ≫ point p r x hx U := pullback.lift_fst _ _ _
  exact e.trans ((Category.assoc (delta (toFirst p r x hx U d)) (delta (point p r x hx U)) (motive p r U)).symm.trans
    ((congrArg (fun k => delta k ≫ motive p r U) a.symm).trans (Category.assoc (delta (finalPoint p r x hx U d)) (delta (finalPath p r x hx U d)) (motive p r U))))


variable {p r x U d}
    (h : IsPullback m q p s) (k : IsPullback n t r m)
    (hy : y ≫ t = 𝟙 _) (e : y ≫ n = m ≫ x)
    (P : δ Y ⟶ U) (z : δ B ⟶ M) (u : z ≫ d = delta y ≫ P)

include h k hy e in
theorem present_motive :
    ∃ (σ : L ⟶ _) (j : B ⟶ _) (l : Y ⟶ _),
      σ ≫ motives p r U = s ∧ IsPullback j q (first p r U) σ ∧ j ≫ forget p r U = m ∧
      IsPullback l t (rest p r U) j ∧ l ≫ path p r U = n ∧
      y ≫ l = j ≫ point p r x hx U ∧ delta l ≫ motive p r U = P := by
  obtain ⟨σ, a, b⟩ := applyAt_exists (k.paste_vert h)
    (i := toUnit _) (q := toUnit U) P rfl
  obtain ⟨j, v, w⟩ := present h (IsPullback.of_hasPullback p (motives p r U)) a
  obtain ⟨l, f, g⟩ := present k (IsPullback.of_hasPullback r (forget p r U)) w
  refine ⟨σ, j, l, a, v, w, f, g, ?_, ?_⟩
  · apply (IsPullback.of_hasPullback r (forget p r U)).hom_ext
    · change (y ≫ l) ≫ path p r U = (j ≫ point p r x hx U) ≫ path p r U
      erw [Category.assoc, g, e, Category.assoc, point_map, ← Category.assoc, w]
    · change (y ≫ l) ≫ rest p r U = (j ≫ point p r x hx U) ≫ rest p r U
      erw [Category.assoc, f.w, ← Category.assoc, hy, Category.id_comp, Category.assoc, point_over, Category.comp_id]
  · exact (read_argument (k.paste_vert h) (square p r U) a l
      (f.paste_vert v).w g).trans b

include h k hy e u in
theorem present_arguments :
    ∃ (σ : L ⟶ _) (j : B ⟶ _) (l : Y ⟶ _),
      σ ≫ branches p r x hx U d ≫ motives p r U = s ∧
      IsPullback j q (last p r x hx U d) σ ∧ j ≫ toFirst p r x hx U d ≫ forget p r U = m ∧
      IsPullback l t (finalRest p r x hx U d) j ∧ l ≫ finalPath p r x hx U d ≫ path p r U = n ∧
      y ≫ l = j ≫ finalPoint p r x hx U d ∧ delta l ≫ family p r x hx U d = P ∧
      delta j ≫ datum p r x hx U d = z := by
  obtain ⟨σ, j, l, a, v, w, f, g, b, c⟩ := present_motive hx h k hy e P
  have o : z ≫ d = delta j ≫ datumCode p r x hx U := by
    have eq := congrArg (fun i => delta i ≫ motive p r U) b
    exact u.trans ((congrArg (delta y ≫ ·) c.symm).trans
      ((Category.assoc _ _ _).symm.trans (eq.trans (Category.assoc (delta j)
        (delta (point p r x hx U)) (motive p r U)))))
  obtain ⟨τ, A, B⟩ := applyAt_exists v (i := datumCode p r x hx U) z o
  obtain ⟨j', V, W⟩ := present v (IsPullback.of_hasPullback _ (branches p r x hx U d)) A
  obtain ⟨l', F, G⟩ := present f (IsPullback.of_hasPullback _ (toFirst p r x hx U d)) W
  refine ⟨τ, j', l', ?_, V, ?_, F, ?_, ?_, ?_, ?_⟩
  · erw [← Category.assoc, A, a]
  · erw [← Category.assoc, W, w]
  · erw [← Category.assoc, G, g]
  · apply (IsPullback.of_hasPullback (rest p r U) (toFirst p r x hx U d)).hom_ext
    · erw [Category.assoc, G, b, Category.assoc, finalPoint, pullback.lift_fst, ← Category.assoc, W]
    · erw [Category.assoc, F.w, ← Category.assoc, hy, Category.id_comp, Category.assoc, finalPoint,
        pullback.lift_snd, Category.comp_id]
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (fun i => delta i ≫ motive p r U) G).trans c)
  · exact (read_argument v (IsPullback.of_hasPullback _ (branches p r x hx U d)) A j' V.w W).trans B


structure Solution (x : A ⟶ X) (P : δ X ⟶ U) (d : M ⟶ U) (z : δ A ⟶ M) where
  value : δ X ⟶ M
  over : value ≫ d = P
  beta : Line (δ A) M
  vertical : beta.Above d (Line.const (delta x ≫ P))
  start : beta.atEnd false = delta x ≫ value
  finish : beta.atEnd true = z

abbrev Rule (p : A ⟶ K) (r : X ⟶ A) (x : A ⟶ X) (hx : x ≫ r = 𝟙 _) (d : M ⟶ U) :=
  Solution (finalPoint p r x hx U d) (family p r x hx U d) d (datum p r x hx U d)

variable {P z} {Z : δ A ⟶ M} {T : δ X ⟶ U}
    (C : Solution x T d Z)

def Solution.pre (C : Solution x T d Z) (e : y ≫ n = m ≫ x) :
    Solution y (delta n ≫ T) d (delta m ≫ Z) where
  value := delta n ≫ C.value
  over := by rw [Category.assoc, C.over]
  beta := C.beta.reindex (delta m)
  vertical := by
    have a : delta m ≫ delta x ≫ T = delta y ≫ delta n ≫ T := by
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (fun z => delta z ≫ T) e.symm
    intro X I t j
    exact (C.vertical (atLabel (delta m) t) j).trans (congrArg (fun z => atLabel z t) a)
  start := by
    change delta m ≫ C.beta.atEnd false = _
    rw [C.start, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun z => delta z ≫ C.value) e.symm
  finish := congrArg (delta m ≫ ·) C.finish

def Application {hx : x ≫ r = 𝟙 _} (R : Rule p r x hx d) (q : B ⟶ L) (t : Y ⟶ B) (y : B ⟶ Y)
    (m : B ⟶ A) (s : L ⟶ K) (n : Y ⟶ X) (P : δ Y ⟶ U) (z : δ B ⟶ M) : Prop :=
    ∃ (σ : L ⟶ _) (j : B ⟶ _) (l : Y ⟶ _) (S : Solution y P d z),
      σ ≫ branches p r x hx U d ≫ motives p r U = s ∧
      IsPullback j q (last p r x hx U d) σ ∧ j ≫ toFirst p r x hx U d ≫ forget p r U = m ∧
      IsPullback l t (finalRest p r x hx U d) j ∧ l ≫ finalPath p r x hx U d ≫ path p r U = n ∧
      y ≫ l = j ≫ finalPoint p r x hx U d ∧ delta l ≫ family p r x hx U d = P ∧
      delta j ≫ datum p r x hx U d = z ∧ S.value = delta l ≫ R.value ∧
      S.beta = R.beta.reindex (delta j)

include h k hy e u in
theorem specialize (R : Rule p r x hx d) :
    Application R q t y m s n P z := by
  obtain ⟨σ, j, l, a, b, c, v, w, i, o, z'⟩ := present_arguments hx h k hy e P z u
  subst P z
  exact ⟨σ, j, l, R.pre i, a, b, c, v, w, i, rfl, rfl, rfl, rfl⟩

end Diagonal
end SquareKit.Cubical.SmoothModes.Crisp
