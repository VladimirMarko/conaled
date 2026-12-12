import SquareKit.Internal.Cubical.SmoothCodedPath

/-! Classify two families together. The chosen local product code recovers
composition and the whole patch under the same reindexing. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothConstructorCode
open CategoryTheory Limits SquareKit.Cubical SmoothModes IndexedTree Mixed Mixed.Decoding ConstructorSpace
universe u
variable {A B W E D U V : Ordinary.{u+1}} {a : A ⟶ W} {b : B ⟶ A}
    {p : E ⟶ U} {q : D ⟶ V} {m : A ⟶ E} {n : B ⟶ D} {i : W ⟶ U} {j : A ⟶ V}
    (l₀ : IsPullback m a p i) (r₀ : IsPullback n b q j)

include l₀ r₀ in
theorem product {R : LocalOperations (SectionSpace.display (first p V) (𝟙 _) (second p q))}
    (d : LocalCode R decoderOps) :
    ∃ (w : W ⟶ context p V)
      (f : A ⟶ pullback (index p V) p) (g : B ⟶ pullback q (ConstructorSpace.next p V))
      (l : IsPullback f a (first p V) w) (r : IsPullback g b (second p q) f),
      w ≫ index p V = i ∧ f ≫ input p V = m ∧ f ≫ ConstructorSpace.next p V = j ∧
      g ≫ output p q = n ∧
      ∃ (Q : LocalOperations (SectionSpace.display a (𝟙 _) b)) (c : LocalCode Q decoderOps),
        c.code = w ≫ d.code ∧ c.map = SectionSpace.compare l r ≫ d.map ∧
        Composition.pull local_lawful c.square = Q.comp ∧ localPatch.pull c.square = Q.patch := by
  obtain ⟨w, f, g, x, l, y, z, r, o⟩ := classify l₀ r₀
  let c := d.pre (SectionSpace.product_square l r)
  exact ⟨w, f, g, l, r, x, y, z, o, _, c, rfl, rfl, c.recover, c.patches⟩

include l₀ r₀ in
theorem dependentSum {R : LocalOperations (second p q ≫ first p V)}
    (d : LocalCode R decoderOps) :
    ∃ (w : W ⟶ context p V)
      (f : A ⟶ pullback (index p V) p) (g : B ⟶ pullback q (ConstructorSpace.next p V))
      (_l : IsPullback f a (first p V) w) (_r : IsPullback g b (second p q) f),
      w ≫ index p V = i ∧ f ≫ input p V = m ∧ f ≫ ConstructorSpace.next p V = j ∧
      g ≫ output p q = n ∧
      ∃ (Q : LocalOperations (b ≫ a)) (c : LocalCode Q decoderOps),
        c.code = w ≫ d.code ∧ c.map = g ≫ d.map ∧
        Composition.pull local_lawful c.square = Q.comp ∧ localPatch.pull c.square = Q.patch := by
  obtain ⟨w, f, g, x, l, y, z, r, o⟩ := classify l₀ r₀
  let c := d.pre (r.paste_vert l)
  exact ⟨w, f, g, l, r, x, y, z, o, _, c, rfl, rfl, c.recover, c.patches⟩

variable (sa : SmallFibers.{u+1, u} a) (sb : SmallFibers.{u+1, u} b)
    {F : Composition a} (hF : F.Lawful) (P : LocalOperations b) (Q : LocalOperations a)

abbrev mixed := product (classifyFilled sa hF).square (classifyLocal sb P).square piMixed
abbrev sum := dependentSum (classifyLocal sa Q).square (classifyLocal sb P).square sigmaLocal
end Examples.SmoothConstructorCode
