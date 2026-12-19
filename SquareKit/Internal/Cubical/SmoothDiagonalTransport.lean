import SquareKit.Internal.Cubical.SmoothDiagonalRule
import SquareKit.Internal.Cubical.SmoothRecenterChange

/-! Pull the recentering through the motive parameter, extend the family
code there, then pull both through the branch parameter and transport. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf SectionSpace Recenter
universe u
variable {A X : Context.{u}} {r : X ⟶ A} {x : A ⟶ X}
    {U M T : Ordinary.{u}} {i : δ X ⟶ T} {p : T ⟶ δ A}
    (R : Presentation (delta r) (delta x) i p)
    {d : M ⟶ U} {G : Composition d} (hg : G.Lawful)
    {P : δ X ⟶ U} {z : δ A ⟶ M}
    (hz : z ≫ d = delta x ≫ P) {θ : T ⟶ U} (w : i ≫ θ = P)

include hg hz w in
theorem solve :
    let k := IsPullback.of_hasPullback d θ
    let b := k.lift z (delta x ≫ i) (by rw [hz, Category.assoc, w])
    ∃ (I : Induction (Composition.pull hg k) (delta x ≫ i) p b)
      (S : Solution x P d z), I.path = R.center.path ∧
      S.value = i ≫ I.lift.atEnd true ≫ pullback.fst d θ ∧ S.beta = I.beta.post (pullback.fst d θ) := by
  intro k b
  have e : b ≫ pullback.snd d θ = delta x ≫ i := k.lift_snd _ _ _
  have a : b ≫ pullback.fst d θ = z := k.lift_fst _ _ _
  have l := Composition.pull_lawful hg k
  obtain ⟨I, h⟩ := R.center.induce l e
  refine ⟨I, ⟨_, ?_, _, ?_, ?_, ?_⟩, h, rfl, rfl⟩
  · rw [Category.assoc, Category.assoc, k.w, ← Category.assoc _ (pullback.snd _ _),
      I.section_over l, Category.id_comp, w]
  · intro X J v j
    have g : (delta x ≫ i) ≫ θ = delta x ≫ P := by rw [Category.assoc, w]
    exact (congrArg (fun m => atLabel m (I.beta.val v j)) k.w).trans
      ((congrArg (atLabel θ) (I.vertical v j)).trans (congrArg (fun m => atLabel m v) g))
  · exact (congrArg (· ≫ pullback.fst d θ) I.begin_at).trans (by simp only [Category.assoc])
  · exact (congrArg (· ≫ pullback.fst d θ) I.end_at).trans a


variable {K B Y : Context.{u}} {s : B ⟶ A} {t : Y ⟶ B} {n : Y ⟶ X} {y : B ⟶ Y}
    (h : IsPullback n t r s) (hy : y ≫ t = 𝟙 _) (v : y ≫ n = s ≫ x)

include h hy v in
theorem pull_parameters {F : Composition (delta s)} (hs : F.Lawful) :
    ∃ (j : δ Y ⟶ pullback p (delta s))
      (D : Presentation (delta t) (delta y) j (pullback.snd _ _)),
      IsPullback j (delta n) (pullback.fst _ _) i ∧
      D.center.path.post (pullback.fst _ _) = R.center.path.reindex (pullback.fst _ _) ∧
      D.center.square.post (pullback.fst _ _) = R.center.square.reindex (cylinderMap (delta s)) :=
  R.pull (IsPullback.of_hasPullback p _) (constant_square h) (congrArg delta hy) (congrArg delta v) hs

include R hg h hy v w in
theorem solve_datum {F : Composition (delta s)} (hs : F.Lawful)
    {datum : δ B ⟶ M} (e : datum ≫ d = delta y ≫ delta n ≫ P) :
    Nonempty (Solution y (delta n ≫ P) d datum) := by
  obtain ⟨j, D, a, _, _⟩ := pull_parameters R h hy v hs
  have b : j ≫ pullback.fst p (delta s) ≫ θ = delta n ≫ P := by
    rw [← Category.assoc, a.w, Category.assoc, w]
  obtain ⟨I, S, _, _, _⟩ := solve D hg e b
  exact ⟨S⟩

variable (L : LocalOperations (toUnit U)) (Q : LocalOperations d)
    {H : Composition (delta r)} (hr : H.Lawful)

include R L in
theorem extend (P : δ X ⟶ U) :
    ∃ θ : T ⟶ U, i ≫ θ = P := by
  obtain ⟨θ, e, _⟩ := LocalLifting.lift R.lifting L.patch L.lawful P (toUnit T) (by
    apply NatTrans.ext
    funext Z
    exact (Presheaf.terminal_unique _).trans (Presheaf.terminal_unique _).symm)
  exact ⟨θ, e⟩

variable {π : A ⟶ K} (hx : x ≫ r = 𝟙 _) {F : Composition (delta π)} (hp : F.Lawful)

include R L Q hr hp in
theorem bind : Nonempty (Rule π r x hx d) := by
  have a := Composition.total_lawful hr hp
  let J := L.product (toUnit _) a
  have h := (Flat.Pair.stagesAt J.lawful).compose_lawful
  have b := Composition.pull_lawful h (constant_square (IsPullback.of_hasPullback π (motives π r U)).flip)
  obtain ⟨j, D, _, _, _⟩ := pull_parameters R
    (IsPullback.of_hasPullback r (forget π r U)) (point_over π r x hx U) (point_map π r x hx U) b
  obtain ⟨θ, w⟩ := extend D L (motive π r U)
  have r₁ := Composition.pull_lawful hp (constant_square (IsPullback.of_hasPullback π (motives π r U)))
  let Z := Q.product (datumCode π r x hx U) r₁
  have u := (Flat.Pair.stagesAt Z.lawful).compose_lawful
  have v := Composition.pull_lawful u
    (constant_square (IsPullback.of_hasPullback (first π r U) (branches π r x hx U d)).flip)
  exact solve_datum D Q.lawful w (IsPullback.of_hasPullback (rest π r U) (toFirst π r x hx U d))
    (y := finalPoint π r x hx U d) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) v
    (datum_over π r x hx U d)

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal
