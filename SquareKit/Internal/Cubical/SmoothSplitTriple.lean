import SquareKit.Internal.Cubical.SmoothUniformJ

/-! Separate the last two binders after extending the context by motive and datum. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
variable {A B X D Y : Context.{u}} {a : B ⟶ A} {b : X ⟶ B} {j : D ⟶ A}
    {i : Y ⟶ X} {r : Y ⟶ D}

theorem split (h : IsPullback i r (b ≫ a) j) :
    ∃ p : Y ⟶ pullback a j, IsPullback i p b (pullback.fst _ _) ∧ p ≫ pullback.snd _ _ = r := by
  let t := IsPullback.of_hasPullback a j
  let p := t.lift (i ≫ b) r ((Category.assoc _ _ _).trans h.w)
  have e : p ≫ pullback.snd _ _ = r := t.lift_snd _ _ _
  refine ⟨p, ?_, e⟩
  have u : IsPullback (p ≫ pullback.snd _ _) i j (b ≫ a) := by rw [e]; exact h.flip
  exact (u.of_right (t.lift_fst _ _ _) t.flip).flip

variable {K : Context.{u}} (π : A ⟶ K) (a : B ⟶ A) (b : X ⟶ B) (x : A ⟶ X)
    (hx : x ≫ b ≫ a = 𝟙 _) {M U : Ordinary.{u}} (d : M ⟶ U)

abbrev toEndpoint := toFirst π (b ≫ a) x hx U d ≫ forget π (b ≫ a) U
abbrev toTriple := finalPath π (b ≫ a) x hx U d ≫ path π (b ≫ a) U

theorem endpoint_square :
    IsPullback (toEndpoint π a b x hx d) (last π (b ≫ a) x hx U d) π
      (branches π (b ≫ a) x hx U d ≫ motives π (b ≫ a) U) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

theorem triple_square :
    IsPullback (toTriple π a b x hx d) (finalRest π (b ≫ a) x hx U d)
      (b ≫ a) (toEndpoint π a b x hx d) :=
  (IsPullback.of_hasPullback _ _).paste_horiz (IsPullback.of_hasPullback _ _)

open SectionSpace
variable {π a b x d} {G : Composition (delta π)} {H : Composition (delta a)}
    {I : Composition (delta b)} (hG : G.Lawful) (hH : H.Lawful) (hI : I.Lawful)
    (L : LocalOperations (toUnit U)) (Q : LocalOperations d)

include hG hH hI L Q in
theorem parameters :
    ∃ (F : Composition (delta (motives π (b ≫ a) U)))
      (J : Composition (delta (branches π (b ≫ a) x hx U d))),
      F.Lawful ∧ J.Lawful := by
  have c := Composition.total_lawful (Composition.total_lawful hI hH) hG
  have u := (Flat.Pair.stagesAt (L.product (toUnit _) c).lawful).compose_lawful
  have v := Composition.pull_lawful hG (constant_square (IsPullback.of_hasPullback π (motives π (b ≫ a) U)))
  have w := (Flat.Pair.stagesAt (Q.product (datumCode π (b ≫ a) x hx U) v).lawful).compose_lawful
  exact ⟨_, _, u, w⟩

abbrev second (π : A ⟶ K) (a : B ⟶ A) (b : X ⟶ B) (x : A ⟶ X)
    (hx : x ≫ b ≫ a = 𝟙 _) (d : M ⟶ U) :=
  pullback.snd a (toEndpoint π a b x hx d)

abbrev third (π : A ⟶ K) (a : B ⟶ A) (b : X ⟶ B) (x : A ⟶ X)
    (hx : x ≫ b ≫ a = 𝟙 _) (d : M ⟶ U) :=
  (split (triple_square π a b x hx d)).choose

include hG hH hI in
theorem arguments (d : M ⟶ U) :
    ∃ (F : Composition (delta (last π (b ≫ a) x hx U d)))
      (J : Composition (delta (second π a b x hx d)))
      (R : Composition (delta (third π a b x hx d))),
      F.Lawful ∧ J.Lawful ∧ R.Lawful := by
  exact ⟨_, _, _, Composition.pull_lawful hG (constant_square (endpoint_square π a b x hx d)),
    Composition.pull_lawful hH (constant_square (IsPullback.of_hasPullback _ _)),
    Composition.pull_lawful hI (constant_square (split (triple_square π a b x hx d)).choose_spec.1)⟩

universe v
theorem arguments_small (d : M ⟶ U)
    (g : SmallFibers.{u,v} (delta π)) (h : SmallFibers.{u,v} (delta a))
    (i : SmallFibers.{u,v} (delta b)) :
    SmallFibers.{u,v} (delta (last π (b ≫ a) x hx U d)) ∧
    SmallFibers.{u,v} (delta (second π a b x hx d)) ∧
    SmallFibers.{u,v} (delta (third π a b x hx d)) :=
  ⟨SmallFibers.pull g (constant_square (endpoint_square π a b x hx d)),
    SmallFibers.pull h (constant_square (IsPullback.of_hasPullback _ _)),
    SmallFibers.pull i (constant_square (split (triple_square π a b x hx d)).choose_spec.1)⟩

theorem datum_small (s : SmallFibers.{u,v} d)
    (g : SmallFibers.{u,v} (delta π)) :
    SmallFibers.{u,v} (delta (branches π (b ≫ a) x hx U d)) :=
  Flat.raw_small (SectionSpace.small_fibers (datumCode π (b ≫ a) x hx U)
    (SmallFibers.pull g (constant_square (IsPullback.of_hasPullback π (motives π (b ≫ a) U)))) s)

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal
