import SquareKit.Internal.Cubical.SmoothUnivalence
import SquareKit.Internal.Cubical.SmoothMappedRestriction
import SquareKit.Internal.Cubical.SmoothFiberAction

/-! Take the crisp parameter of internal equivalences and map the
generic inverse data once. Evaluate both representations at a supplied
equivalence over a change of the ambient context. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter Decoding
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    (Z : Leaf D) {K : Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K} {s t : K ⟶ F.codes} {f : A ⟶ F.total} {g : B ⟶ F.total}
    (h : IsPullback f p F.family (delta s)) (k : IsPullback g q F.family (delta t))

abbrev equivBase (p : A ⟶ δ K) (q : B ⟶ δ K) := (EquivalenceSpace.display p q).app here

variable {X Y : Ordinary.{u+1}} {r : X ⟶ δ ((EquivalenceSpace.total p q).obj here)}
    {b : Y ⟶ δ ((EquivalenceSpace.total p q).obj here)} {i : X ⟶ A} {j : Y ⟶ B}
    (l : IsPullback i r p (delta (equivBase p q))) (m : IsPullback j b q (delta (equivBase p q)))

structure EquivInput where
  left : Fiber Z (composite l h)
  right : Fiber Z (composite m k)
  fn : X ⟶ Y
  original : EquivalenceSpace.Represents p q (delta (equivBase p q))
    (Flat.eval (EquivalenceSpace.total p q)) r b fn i j
  inverse : VerticalInverse r b fn
  image : VerticalInverse (Flat.display r) (Flat.display b) (mapped inverse.over)
  term : δ ((EquivalenceSpace.total p q).obj here) ⟶ EquivalenceSpace.total (Flat.display r) (Flat.display b)
  represents : EquivalenceSpace.Represents (Flat.display r) (Flat.display b) (𝟙 _) term
    (Flat.display r) (Flat.display b) (mapped inverse.over) (𝟙 _) (𝟙 _)
  backward : image.inv = mapped inverse.inv_over
  first : left.Acts (fn ≫ inverse.inv) inverse.left image.left
  second : right.Acts (inverse.inv ≫ fn) inverse.right image.right

theorem equiv_input : Nonempty (EquivInput Z h k l m) := by
  obtain ⟨P⟩ := fiber Z (composite l h)
  obtain ⟨Q⟩ := fiber Z (composite m k)
  obtain ⟨a, o, ⟨V⟩⟩ := LineTransport.read l m (Flat.eval _) (Flat.eval_over _)
  obtain ⟨W, y, d, e⟩ := P.preserve Q V
  obtain ⟨z, w⟩ := EquivalenceSpace.represents W
    (Flat.filled (F.operations.pull (composite m k)).lawful)
    (Flat.filled (F.operations.pull (composite l h)).lawful)
  exact ⟨⟨P, Q, a, o, V, W, z, w, y, d, e⟩⟩

namespace EquivInput
variable {Z h k l m} (G : EquivInput Z h k l m)
    {L : Presheaf.Context.{u+1}} {σ : L ⟶ K} (z : δ L ⟶ EquivalenceSpace.total p q)
    (e : z ≫ EquivalenceSpace.display p q = delta σ)
    {U V : Ordinary.{u+1}} {a : U ⟶ δ L} {d : V ⟶ δ L} {x : U ⟶ X} {y : V ⟶ Y}
    (u : IsPullback x a r (delta (z.app here))) (v : IsPullback y d b (delta (z.app here)))

include e in
theorem specialize :
    ∃ (c : U ⟶ V) (S : VerticalInverse a d c)
      (T : VerticalInverse (Flat.display a) (Flat.display d) (mapped S.over)),
      IsPullback (x ≫ i) a p (delta σ) ∧ IsPullback (y ≫ j) d q (delta σ) ∧
      EquivalenceSpace.Represents p q (delta σ) z a d c (x ≫ i) (y ≫ j) ∧
      EquivalenceSpace.Represents (Flat.display r) (Flat.display b) (delta (z.app here))
        (delta (z.app here) ≫ G.term) (Flat.display a) (Flat.display d) (mapped S.over)
        (Flat.change u) (Flat.change v) ∧
      G.inverse.Restricts S x y ∧ G.image.Restricts T (Flat.change u) (Flat.change v) ∧
      T.inv = mapped S.inv_over := by
  obtain ⟨c, S, T, o, w, t⟩ := mapped_restrict u v G.inverse G.image G.backward
  have r₀ : delta (z.app here) ≫ delta (equivBase p q) = delta σ :=
    congrArg delta (NatTrans.congr_app e here)
  have p₀ := u.paste_horiz l
  have q₀ := v.paste_horiz m
  have s₀ := LineTransport.restrict G.original u v S.over o.forward
  erw [r₀] at p₀ q₀
  erw [r₀, Flat.raw_eval] at s₀
  exact ⟨c, S, T, p₀, q₀, s₀, G.represents.pre (Flat.square u) (Flat.square v)
    T.over w.forward, o, w, t⟩

variable {z} {α : U ⟶ A} {β : V ⟶ B} {c : U ⟶ V}

theorem at_map (p₀ : IsPullback α a p (delta σ)) (q₀ : IsPullback β d q (delta σ))
    (o : EquivalenceSpace.Represents p q (delta σ) z a d c α β) :
    ∃ (x : U ⟶ X) (y : V ⟶ Y) (u : IsPullback x a r (delta (z.app here)))
      (v : IsPullback y d b (delta (z.app here))) (S : VerticalInverse a d c)
      (T : VerticalInverse (Flat.display a) (Flat.display d) (mapped S.over)),
      x ≫ i = α ∧ y ≫ j = β ∧
      EquivalenceSpace.Represents (Flat.display r) (Flat.display b) (delta (z.app here))
        (delta (z.app here) ≫ G.term) (Flat.display a) (Flat.display d) (mapped S.over)
        (Flat.change u) (Flat.change v) ∧
      G.inverse.Restricts S x y ∧ G.image.Restricts T (Flat.change u) (Flat.change v) ∧
      T.inv = mapped S.inv_over := by
  have e := o.2.1
  have r₀ : delta (z.app here) ≫ delta (equivBase p q) = delta σ :=
    congrArg delta (NatTrans.congr_app e here)
  obtain ⟨x, u, a₀⟩ := Witness.factor p₀ l r₀
  obtain ⟨y, v, b₀⟩ := Witness.factor q₀ m r₀
  obtain ⟨c', S, T, _, _, O, y₁, y₂⟩ := G.specialize z e u v
  rw [a₀, b₀] at O
  have g₀ : (z ≫ EquivalenceSpace.forget p q) ≫ FunctionGraph.base p q = delta σ :=
    (Category.assoc _ _ _).trans e
  have i₀ : c' = c := q₀.hom_ext
    ((LineTransport.eval_eq p₀ O g₀).symm.trans (LineTransport.eval_eq p₀ o g₀)) (O.1.trans o.1.symm)
  subst c'
  exact ⟨x, y, u, v, S, T, a₀, b₀, y₁, y₂⟩

end EquivInput
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
