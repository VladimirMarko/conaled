import SquareKit.Internal.Cubical.SmoothFlatPaths
import SquareKit.Internal.Cubical.SmoothPathLower

/-! The path comparison for Flat over a crisp context. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points Vertical
universe u
variable {K : Presheaf.Context.{u}} {A : Ordinary.{u}} (p : A ⟶ δ K) (a : Bool → (δ K ⟶ A))

abbrev introEnds := fun i => introMap p (a i)
abbrev source := display (proj p a)
abbrev target := proj (display p) (introEnds p a)

structure Exchange where
  forward : space (proj p a) ⟶ paths (display p) (introEnds p a)
  inverse : VerticalInverse (source p a) (target p a) forward
  action : Vertical.eval (box (proj p a) ≫ forward) =
    (Vertical.eval (pathIso p a).hom).post (box p)

set_option backward.isDefEq.respectTransparency false in
theorem exchange_of_reflected (r : Reflected (raw.map p) (ends a)) :
    Nonempty (Exchange p a) := by
  have h : IsPullback (𝟙 _) (target p a) (target p a) (𝟙 _) := IsPullback.of_horiz_isIso ⟨by simp⟩
  obtain ⟨g, v, o⟩ := VerticalInverse.restrict_exists (mapTrees_pullback (path_square p a)) h r.inverse
  refine ⟨⟨g, v, ?_⟩⟩
  have t := o.forward
  rw [Category.comp_id] at t
  rw [t, box, ← Category.assoc, mapTrees_leaf, Category.assoc, eval_reindex, r.action]
  rfl

variable {p a} {F : Composition p} (hF : F.Lawful) (ha : ∀ j, a j ≫ p = 𝟙 _)

include hF ha in
theorem exchange : Nonempty (Exchange p a) := by
  obtain ⟨r⟩ := reflected_exists (a := ends a) (lawful hF) (by
    intro j
    exact congrArg raw.map (ha j))
  exact exchange_of_reflected p a r

section
variable {K : Presheaf.Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    {a : Bool → (δ K ⟶ A)} {G : Composition p}

theorem exchange_small (hp : SmallFibers.{u+1, u} p) (hG : G.Lawful)
    (h : ∀ j, a j ≫ p = 𝟙 _) : Nonempty (Exchange p a) := by
  have e : Along (raw.map p) (𝟙 _) (ends a) := ⟨fun j => congrArg raw.map (h j)⟩
  have b : SmallFibers.{u+1, u} (raw.map p) := fun {_ I} w => hp (X := here) (I := I) w
  obtain ⟨c⟩ := e.compare_sections (lawful hG) b
  obtain ⟨r⟩ := c.sections
  exact exchange_of_reflected p a r
end
end SquareKit.Cubical.SmoothModes.Flat
