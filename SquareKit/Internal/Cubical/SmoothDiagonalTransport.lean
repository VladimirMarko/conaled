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

def Realized (S : Solution x P d z) : Prop :=
  let k := IsPullback.of_hasPullback d θ
  let b := k.lift z (delta x ≫ i) (by rw [hz, Category.assoc, w])
  ∃ I : Induction (Composition.pull hg k) (delta x ≫ i) p b,
    I.path = R.center.path ∧
    S.value = i ≫ I.lift.atEnd true ≫ pullback.fst d θ ∧ S.beta = I.beta.post (pullback.fst d θ)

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

structure Change (s : B ⟶ A) (t : Y ⟶ B) (n : Y ⟶ X) (y : B ⟶ Y) where
  leaf : δ Y ⟶ pullback p (delta s)
  pulled : Presentation (delta t) (delta y) leaf (pullback.snd _ _)
  square : IsPullback leaf (delta n) (pullback.fst _ _) i
  path : pulled.center.path.post (pullback.fst _ _) = R.center.path.reindex (pullback.fst _ _)
  cancel : pulled.center.square.post (pullback.fst _ _) = R.center.square.reindex (cylinderMap (delta s))

variable {R} (D : Change R s t n y)

include w in
theorem Change.family_leaf :
    D.leaf ≫ pullback.fst p (delta s) ≫ θ = delta n ≫ P := by
  rw [← Category.assoc, D.square.w, Category.assoc, w]

variable (R)

/-- Choose Family before the datum. Transport reads the value and the
whole computation line from the same induction. -/
structure Binding (π : A ⟶ K) (hx : x ≫ r = 𝟙 _) (Q : LocalOperations d) where
  before : Change R (forget π r U) (rest π r U) (path π r U) (point π r x hx U)
  familyName : pullback p (delta (forget π r U)) ⟶ U
  computes : before.leaf ≫ familyName = motive π r U
  afterDatum : Change before.pulled (toFirst π r x hx U d) (finalRest π r x hx U d)
    (finalPath π r x hx U d) (finalPoint π r x hx U d)
  rule : Rule π r x hx d
  transport : Realized afterDatum.pulled Q.lawful (datum_over π r x hx U d)
    (afterDatum.family_leaf computes) rule

abbrev Before (π : A ⟶ K) (hx : x ≫ r = 𝟙 _) (U : Ordinary.{u}) :=
  Change R (forget π r U) (rest π r U) (path π r U) (point π r x hx U)

include L hr hp in
theorem binding_with
    (test : Before R π hx U → (pullback p (delta (forget π r U)) ⟶ U) → Prop)
    (make : ∀ Z : Before R π hx U,
      ∃ θ, Z.leaf ≫ θ = motive π r U ∧ test Z θ) :
    ∃ J : Binding R π hx Q, test J.before J.familyName := by
  have a := Composition.total_lawful hr hp
  let J := L.product (toUnit _) a
  have h := (Flat.Pair.stagesAt J.lawful).compose_lawful
  have b := Composition.pull_lawful h (constant_square (IsPullback.of_hasPullback π (motives π r U)).flip)
  obtain ⟨j, D, e, q, g⟩ := pull_parameters R
    (IsPullback.of_hasPullback r (forget π r U)) (point_over π r x hx U) (point_map π r x hx U) b
  let Z₁ : Change R (forget π r U) (rest π r U) (path π r U) (point π r x hx U) := ⟨j, D, e, q, g⟩
  obtain ⟨θ, w, w₁⟩ := make Z₁
  have r₁ := Composition.pull_lawful hp (constant_square (IsPullback.of_hasPullback π (motives π r U)))
  let Z := Q.product (datumCode π r x hx U) r₁
  have u := (Flat.Pair.stagesAt Z.lawful).compose_lawful
  have v := Composition.pull_lawful u
    (constant_square (IsPullback.of_hasPullback (first π r U) (branches π r x hx U d)).flip)
  obtain ⟨j₂, D₂, e₂, q₂, g₂⟩ := pull_parameters D (IsPullback.of_hasPullback (rest π r U) (toFirst π r x hx U d))
    (y := finalPoint π r x hx U d) (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _) v
  let Z₂ : Change D (toFirst π r x hx U d) (finalRest π r x hx U d)
      (finalPath π r x hx U d) (finalPoint π r x hx U d) := ⟨j₂, D₂, e₂, q₂, g₂⟩
  obtain ⟨I, S, rI⟩ := solve D₂ Q.lawful (datum_over π r x hx U d) (Z₂.family_leaf w)
  exact ⟨⟨Z₁, θ, w, Z₂, S, I, rI⟩, w₁⟩

include R L Q hr hp in
theorem binding : Nonempty (Binding R π hx Q) := by
  obtain ⟨J, _⟩ := binding_with R L Q hr hx hp (fun _ _ => True) (fun Z => by
    obtain ⟨θ, e⟩ := extend Z.pulled L (motive π r U)
    exact ⟨θ, e, trivial⟩)
  exact ⟨J⟩

include R L Q hr hp in
theorem bind : Nonempty (Rule π r x hx d) := by
  obtain ⟨J⟩ := binding R L Q hr hx hp
  exact ⟨J.rule⟩

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal
