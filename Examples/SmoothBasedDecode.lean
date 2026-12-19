import Examples.SmoothRecenter
import SquareKit.Internal.Cubical.SmoothFlatPreservation

/-! Read the recovered comparison and the action of Flat on an equivalence. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothBasedDecode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat
universe u
variable {K : Context.{u+1}} {A B D : Ordinary.{u+1}} {p : A ⟶ δ K}
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {x : δ K ⟶ A} (hx : x ≫ p = 𝟙 _)
    {q : B ⟶ δ (A.obj here)} {m : B ⟶ A}
    (h : IsPullback m q p (delta (p.app here)))

include P s hx h in
theorem coherent :
    ∃ (a : Bool → (δ (A.obj here) ⟶ B)) (ha : ∀ j, a j ≫ q = 𝟙 _)
      (c : Extension (Flat.box p) (source q a)) (d : Decoded hx c)
      (U : ReflexiveComparison q a (x.app here))
      (n : paths (Flat.display q) (introEnds q a) ⟶ (Recenter.singleton (intro_over p hx)).total),
      a false ≫ m = raw.map p ≫ x ∧ a true ≫ m = Flat.eval A ∧
      d.laws.Restricts U.laws c.unit n ∧ U.path = d.reflPath ∧
      Witness.Joined (proj q a) (source q a) (U.decode ≫ Flat.ap (P.pull h).patch (P.pull h).lawful a)
        (pathsCounit (P.pull h).patch (P.pull h).lawful ha) := by
  obtain ⟨a, ha, l, r⟩ := match_arguments hx h
  obtain ⟨c, _, _⟩ := match_code h ha P s
  obtain ⟨d⟩ := reconstruct hx h ha l r P c (SmoothRecenter.exchange h ha P s).inverse s
  obtain ⟨U, n, k⟩ := d.coherent h ha l r (P.pull h) (SmallFibers.pull s h)
  exact ⟨a, ha, c, d, U, n, l, r, k⟩

variable {a : Bool → (δ K ⟶ A)} (ha : ∀ j, a j ≫ p = 𝟙 _)

theorem represents_at_pair :
    ∃ z : δ K ⟶ EquivalenceSpace.total (source p a) (target p a),
      EquivalenceSpace.Represents (source p a) (target p a) (𝟙 _) z
        (source p a) (target p a) (at_pair ha P s).choose (𝟙 _) (𝟙 _) := by
  obtain ⟨v, _⟩ := (at_pair ha P s).choose_spec
  exact EquivalenceSpace.represents v (targetOps ha P.lawful).lawful (sourceOps ha P.lawful).lawful

variable {d : D ⟶ δ K} {f : A ⟶ D} (Q : LocalOperations d)
    (t : SmallFibers.{u+1,u} d) (v : VerticalInverse p d f)

example : (preserve P s Q t v).inv = mapped v.inv_over := rfl

example :
    (preserve P s Q t v).left =
      recovery P s v.over v.inv_over v.left v.left_over v.left_start v.left_finish ∧
    (preserve P s Q t v).right =
      recovery Q t v.inv_over v.over v.right v.right_over v.right_start v.right_finish :=
  ⟨rfl, rfl⟩

example := preserve_term P s Q t v

example {z : δ K ⟶ EquivalenceSpace.total p d}
    (e : z ≫ EquivalenceSpace.display p d = 𝟙 _) := preserve_internal P s Q t e

/- Naturality for a map of displays, allowing independent
choices of the recovered identity comparisons on domain and codomain. -/
include P s hx h Q t in
theorem natural (hf : f ≫ d = p) {E : Ordinary.{u+1}} {e : E ⟶ δ (D.obj here)} {n : E ⟶ D}
    (k : IsPullback n e d (delta (d.app here))) :
    ∃ (b : Bool → (δ (A.obj here) ⟶ B)) (c : Bool → (δ (D.obj here) ⟶ E))
      (U : ReflexiveComparison q b (x.app here)) (V : ReflexiveComparison e c ((x ≫ f).app here))
      (g : B ⟶ E) (w : g ≫ e = q ≫ delta (f.app here))
      (j : ∀ i, b i ≫ g = delta (f.app here) ≫ c i),
      g ≫ n = m ≫ f ∧ Witness.Joined (target e c) (source q b ≫ delta (f.app here))
        (U.decode ≫ mapBoxPath w j) (mapPathBox w j ≫ V.decode) := by
  obtain ⟨b, hb, _, _, U, _, l, r, _⟩ := coherent P s hx h
  have y : (x ≫ f) ≫ d = 𝟙 _ := by rw [Category.assoc, hf, hx]
  obtain ⟨c, hc, _, _, V, _, u, z, _⟩ := coherent Q t y k
  exact ⟨b, c, U, V, generic_natural h k hb hc l r u
    z hf Q t U V⟩

end Examples.SmoothBasedDecode
