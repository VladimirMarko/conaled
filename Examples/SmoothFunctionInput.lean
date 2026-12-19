import Examples.SmoothNamedCoherence
import SquareKit.Internal.Cubical.SmoothFunctionNaturality

/-! Name an arbitrary function and read the restricted naturality computation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothFunctionInput
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax
  IndexedTree Points StageFilling Vertical Mixed Flat Decoding FunctionGraph PathCode SmoothOpenCode
universe u
variable {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {A B : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K}

theorem actual {s t : K ⟶ flatCodes.{u}.codes} {f : A ⟶ flatCodes.{u}.total}
    {g : B ⟶ flatCodes.{u}.total}
    (h : IsPullback f p flatCodes.family (delta s)) (k : IsPullback g q flatCodes.family (delta t)) :
    ∃ (N : PathCode flatCodes.{u}) (E : N.InductionAt) (D : N.Decoder E) (Z : Leaf D),
      N.Induces Types.own E ∧
      Nonempty (FunctionInput Z h k (IsPullback.of_hasPullback p (delta (crispBase p q)))
        (IsPullback.of_hasPullback q (delta (crispBase p q)))) := by
  obtain ⟨N, E, D, _, H, ⟨Z⟩⟩ := SmoothNamedCoherence.actual.{u}
  exact ⟨N, E, D, Z, H, function_input Z h k _ _⟩

variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {s t : K ⟶ F.codes} {f : A ⟶ F.total} {g : B ⟶ F.total}
    {h : IsPullback f p F.family (delta s)} {k : IsPullback g q F.family (delta t)}
    {X Y : Ordinary.{u+1}} {r : X ⟶ δ ((FunctionGraph.functions p q).obj here)}
    {b : Y ⟶ δ ((FunctionGraph.functions p q).obj here)} {i : X ⟶ A} {j : Y ⟶ B}
    {l : IsPullback i r p (delta (crispBase p q))} {m : IsPullback j b q (delta (crispBase p q))}
    (G : FunctionInput Z h k l m)
    {L : SquareKit.Cubical.Presheaf.Context.{u+1}} {σ : L ⟶ K}
    {U V : Ordinary.{u+1}} {a : U ⟶ δ L} {d : V ⟶ δ L}
    {α : U ⟶ A} {β : V ⟶ B} {c : U ⟶ V}
    (p₀ : IsPullback α a p (delta σ)) (q₀ : IsPullback β d q (delta σ))
    (o : c ≫ d = a)

include p₀ q₀ o in
theorem at_map :
    ∃ (z : δ L ⟶ FunctionGraph.functions p q) (e : z ≫ FunctionGraph.base p q = delta σ)
      (x : U ⟶ X) (y : V ⟶ Y) (u : IsPullback x a r (delta (z.app here)))
      (v : IsPullback y d b (delta (z.app here)))
      (P : Fiber Z (composite u (composite l h))) (Q : Fiber Z (composite v (composite m k)))
      (C : Fiber.Change u P G.left) (R : Fiber.Change v Q G.right)
      (W : Fiber.AtFunction C R c G.proof),
      SectionSpace.atSquare p₀.flip (i := p) (q := q) z e = c ≫ β ∧
      x ≫ i = α ∧ y ≫ j = β ∧ c ≫ y = x ≫ FunctionGraph.generic l m ∧
      W.line.post (onTarget R.right R.ends) =
        G.proof.run.line.reindex (onSource C.right C.ends P.M.over G.left.M.over) ∧
      W.branch.term.parameter = z.app here ≫ G.proof.run.branch.term.parameter := by
  obtain ⟨z, e, t⟩ := SectionSpace.atSquare_exists p₀.flip (i := p) (q := q) (c ≫ β)
    (by rw [Category.assoc, q₀.w, ← Category.assoc, o, p₀.w])
  obtain ⟨x, y, u, v, P, Q, C, R, s₁, s₂, b₁, ⟨W⟩⟩ := G.specialize e p₀ q₀ o t.symm
  exact ⟨z, e, x, y, u, v, P, Q, C, R, W, t, s₁, s₂, b₁, W.restrict, W.branch.parameter⟩

end Examples.SmoothFunctionInput
