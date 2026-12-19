import SquareKit.Internal.Cubical.SmoothEquivInput

/-! Abstract the mapped equivalence over the crisp argument in the
original context. Application evaluates the chosen representative. -/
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

variable {X Y : Ordinary.{u+1}} {r : X ⟶ δ ((EquivalenceSpace.total p q).obj here)}
    {b : Y ⟶ δ ((EquivalenceSpace.total p q).obj here)} {i : X ⟶ A} {j : Y ⟶ B}
    (l : IsPullback i r p (delta (equivBase p q))) (m : IsPullback j b q (delta (equivBase p q)))

namespace EquivInput
open FunctionGraph
variable {Z h k l m} (G : EquivInput Z h k l m)

variable (p q) in
abbrev domainMap : δ ((EquivalenceSpace.total p q).obj here) ⟶ δ K := delta (equivBase p q)
variable (p q) in
abbrev targetMap := EquivalenceSpace.display (Flat.display p) (Flat.display q)

structure Abstraction where
  body : δ ((EquivalenceSpace.total p q).obj here) ⟶ EquivalenceSpace.total (Flat.display p) (Flat.display q)
  represents : EquivalenceSpace.Represents (Flat.display p) (Flat.display q) (delta (equivBase p q))
    body (Flat.display r) (Flat.display b) (mapped G.inverse.over) (Flat.change l) (Flat.change m)
  term : δ K ⟶ FunctionGraph.functions (domainMap p q) (targetMap p q)
  over : term ≫ FunctionGraph.base (domainMap p q) (targetMap p q) = 𝟙 _
  computes : body ≫ sectionOf over (targetMap p q) =
    sectionOf over (domainMap p q) ≫ universal (domainMap p q) (targetMap p q)

theorem abstract_exists : Nonempty G.Abstraction := by
  obtain ⟨w, a⟩ := LineTransport.package (Flat.square l) (Flat.square m) G.image
    (Flat.filled (F.operations.pull (composite l h)).lawful)
    (Flat.filled (F.operations.pull (composite m k)).lawful)
  obtain ⟨t, o, e⟩ := FunctionGraph.classify a.2.1
  exact ⟨⟨w, a, t, o, e⟩⟩

variable {G} (C : G.Abstraction)
    {L : Presheaf.Context.{u+1}} (z : δ L ⟶ EquivalenceSpace.total p q)

def Abstraction.apply :=
  (delta (z.app here) ≫ sectionOf C.over (domainMap p q)) ≫ FunctionGraph.value (domainMap p q) (targetMap p q)

theorem Abstraction.beta : C.apply z = delta (z.app here) ≫ C.body := by
  have w := congrArg (· ≫ output (domainMap p q) (targetMap p q)) C.computes
  erw [Category.assoc, Category.assoc, FunctionGraph.result (domainMap p q) (targetMap p q),
    FunctionGraph.output, sectionOf, pullback.lift_snd, Category.comp_id] at w
  exact (Category.assoc _ _ _).trans (congrArg (delta (z.app here) ≫ ·) w.symm)

theorem Abstraction.pre {H : Presheaf.Context.{u+1}} (τ : H ⟶ L) :
    C.apply (delta τ ≫ z) = delta τ ≫ C.apply z := by
  rw [Abstraction.beta, Abstraction.beta]
  exact Category.assoc (delta τ) (delta (z.app here)) C.body

variable {z} {σ : L ⟶ K} {U V : Ordinary.{u+1}} {a : U ⟶ δ L} {d : V ⟶ δ L}
    {α : U ⟶ A} {β : V ⟶ B} {c : U ⟶ V}

theorem Abstraction.at_map (p₀ : IsPullback α a p (delta σ)) (q₀ : IsPullback β d q (delta σ))
    (o : EquivalenceSpace.Represents p q (delta σ) z a d c α β) :
    ∃ (x : U ⟶ X) (y : V ⟶ Y) (u : IsPullback x a r (delta (z.app here)))
      (v : IsPullback y d b (delta (z.app here))) (S : VerticalInverse a d c)
      (T : VerticalInverse (Flat.display a) (Flat.display d) (mapped S.over)),
      x ≫ i = α ∧ y ≫ j = β ∧
      EquivalenceSpace.Represents (Flat.display p) (Flat.display q) (delta σ)
        (C.apply z) (Flat.display a) (Flat.display d) (mapped S.over)
        (Flat.change p₀) (Flat.change q₀) ∧
      G.inverse.Restricts S x y ∧ G.image.Restricts T (Flat.change u) (Flat.change v) ∧
      T.inv = mapped S.inv_over := by
  obtain ⟨x, y, u, v, S, T, w, e, _, u₁, v₁, t₁⟩ := G.at_map p₀ q₀ o
  refine ⟨x, y, u, v, S, T, w, e, ?_, u₁, v₁, t₁⟩
  have eq : z.app here ≫ equivBase p q = σ := NatTrans.congr_app o.2.1 here
  subst σ
  erw [Abstraction.beta, ← Flat.change_eq (composite u l) p₀ w,
    ← Flat.change_eq (composite v m) q₀ e, Flat.change_comp u l, Flat.change_comp v m]
  exact LineTransport.restrict C.represents (Flat.square u) (Flat.square v) T.over v₁.forward

end EquivInput
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode
