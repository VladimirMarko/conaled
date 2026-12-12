import SquareKit.Internal.Cubical.SmoothExtensionRecovery
import SquareKit.Internal.Cubical.SmoothLocalCriterion

/-! Restrict both maps and both comparison paths, preserving the action on leaves. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothExtensionChange
open SquareKit.Cubical.SmoothModes Mixed Mixed.Extension
open CategoryTheory Limits IndexedTree Decoding
universe u
variable {Y X W B A V : Ordinary.{u+1}} {q : Y ⟶ X} {p : X ⟶ W} {b : B ⟶ A} {a : A ⟶ V}
    {m : A ⟶ X} {n : B ⟶ Y} {s : V ⟶ W}
    (d : Extension (includeLeaf p) (baseMap q))
    (h : IsPullback m a p s) (k : IsPullback n b q m)
    {C D U : Ordinary.{u+1}} {c : C ⟶ U} {e : D ⟶ C} {x : C ⟶ A} {y : D ⟶ B} {t : U ⟶ V}
    (l : IsPullback x c a t) (r : IsPullback y e b x)

include h k l r in
theorem twice {F : Composition p} {G : Composition q} (hF : F.Lawful) (hG : G.Lawful) :
    ∃ (v : d.Compared d.forward)
      (f : trees (b ≫ a) ⟶ (d.pre h k).space) (w : (d.pre h k).Compared f)
      (g : trees (e ≫ c) ⟶ ((d.pre h k).pre l r).space) (z : ((d.pre h k).pre l r).Compared g),
      v.Restricts w (left h k) (d.change h k) ∧
      w.Restricts z (left l r) ((d.pre h k).change l r) ∧
      v.Restricts z (left (l.paste_horiz h) (r.paste_horiz k))
        ((d.pre h k).change l r ≫ d.change h k) ∧
      includeLeaf (e ≫ c) ≫ g = ((d.pre h k).pre l r).both ∧
      g ≫ ((d.pre h k).pre l r).display = relabel c e := by
  obtain ⟨v, _⟩ := d.comparison hF hG
  obtain ⟨f, w, u, i, j⟩ := d.comparison_pre h k v d.forward_leaf d.forward_base
  obtain ⟨g, z, o, s₀, s₁⟩ := (d.pre h k).comparison_pre l r w i j
  have a : left (l.paste_horiz h) (r.paste_horiz k) = left l r ≫ left h k :=
    mapTrees_comp (r.paste_vert l).w (k.paste_vert h).w
  exact ⟨v, f, w, g, z, u, o, a.symm ▸ u.paste o, s₀, s₁⟩
end Examples.SmoothExtensionChange
