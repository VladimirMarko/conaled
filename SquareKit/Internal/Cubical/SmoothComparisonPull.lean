import SquareKit.Internal.Cubical.SmoothFixedNatural
import SquareKit.Internal.Cubical.SmoothCohereChange

/-! Restrict a reconstructed comparison along an endpoint square.
The computation line in the smaller context is pulled back with
specified endpoints, even when the reflexivity context changes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.ReflexiveComparison
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Recenter
universe u
variable {K L I J : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ L}
    {a : Bool → (δ K ⟶ A)} {b : Bool → (δ L ⟶ B)}
    {x : I ⟶ K} {y : J ⟶ L} {s : K ⟶ L} {m : A ⟶ B} {σ : I ⟶ J}
    (h : IsPullback m p q (delta s)) (k : ∀ j, a j ≫ m = delta s ≫ b j)
    (ha : ∀ j, a j ≫ p = 𝟙 _) (hb : ∀ j, b j ≫ q = 𝟙 _)
    (e : x ≫ s = σ ≫ y)
    (V : ReflexiveComparison q b y) (G : Line (δ J) (paths (display q) (introEnds q b)))
    (v : G.Above (target q b) (Line.const (delta y)))
    (d : G.atEnd false = introMap (proj q b) V.path ≫ V.decode)
    (g : G.atEnd true = V.refl)
    {z : δ I ⟶ paths p a} (r : z ≫ proj p a = delta x)
    (c : Vertical.eval z = Line.const (delta x ≫ a false))

include r c ha in
theorem boxed_refl :
    ∃ w : δ I ⟶ paths (display p) (introEnds p a), w ≫ target p a = delta x ∧
      Vertical.eval w = Line.const (delta x ≫ introEnds p a false) := by
  let L := Line.const (delta x ≫ introEnds p a false)
  have b : L.Above (display p) (Line.const (delta x)) := by
    intro X T u j
    exact congrArg (fun f => atLabel f u) (show (delta x ≫ introEnds p a false) ≫ display p = delta x by
      erw [Category.assoc, introEnds, Flat.intro_over p (ha false), Category.comp_id])
  have t (j) : L.atEnd j = delta x ≫ introEnds p a j := by
    have i : delta x ≫ a false = delta x ≫ a j :=
      (congrArg (fun H => Line.atEnd H j) c.symm).trans
        ((eval_end z j).trans (congrArg (· ≫ a j) r))
    exact congrArg (fun f => raw.map f ≫ Flat.box p) i
  exact ⟨abstractPath (delta x) L b t, rfl, eval_abstractPath _ _ _ _⟩

include e v d g r c in
theorem pull (j : BasedInduction (raw.map z)) :
    ∃ (U : ReflexiveComparison p a x) (H : Line (δ I) (paths (display p) (introEnds p a))),
      U.path = z ∧ V.laws.Restricts U.laws (onSource h k ha hb) (onTarget h k) ∧
      U.refl ≫ onTarget h k = delta σ ≫ V.refl ∧
      H.Above (target p a) (Line.const (delta x)) ∧
      H.atEnd false = introMap (proj p a) U.path ≫ U.decode ∧ H.atEnd true = U.refl ∧
      H.post (onTarget h k) = G.reindex (delta σ) := by
  have t := target_square h k ha hb
  obtain ⟨f, F, l⟩ := VerticalInverse.restrict_exists (source_square h k ha hb) t V.laws
  obtain ⟨w, u, o⟩ := boxed_refl ha r c
  have i : introMap (proj p a) z ≫ onSource h k ha hb = delta σ ≫ introMap (proj q b) V.path := by
    rw [onSource, change, introMap, Category.assoc, box, mapTrees_leaf, ← Category.assoc,
      ← raw.map_comp, maps_refl_pre h.w k e r V.over c V.constant, raw.map_comp, Category.assoc]
    rfl
  have y₀ : w ≫ onTarget h k = delta σ ≫ V.refl :=
    maps_refl_pre (square h).w (change_ends h k) e u V.projects o V.value
  have b₀ : (introMap (proj p a) z ≫ f) ≫ target p a = delta x := by
    rw [Category.assoc, F.over, introMap, source, display, box, Category.assoc, leaf_over,
      ← raw.map_comp, r]
    rfl
  have b₁ : (introMap (proj p a) z ≫ f) ≫ onTarget h k = delta σ ≫ introMap (proj q b) V.path ≫ V.decode := by
    erw [Category.assoc, l.forward, ← Category.assoc, i, Category.assoc]
  have sq : delta σ ≫ delta y = delta x ≫ delta s := congrArg delta e.symm
  obtain ⟨H, a₀, a₁, a₂, a₃⟩ := pull_join t sq b₀ u b₁ y₀ v d g
  exact ⟨⟨z, r, c, j, f, F, w, u, o, H, a₀, a₁, a₂⟩, H, rfl, l, y₀, a₀, a₁, a₂, a₃⟩

end SquareKit.Cubical.SmoothModes.Flat.ReflexiveComparison
