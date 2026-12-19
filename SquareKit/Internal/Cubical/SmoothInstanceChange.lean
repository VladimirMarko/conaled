import SquareKit.Internal.Cubical.SmoothInstanceUnique

/-! Compare solutions in their target displays by reading the two
coordinates of the original classifying square. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
variable {A X K B Y L : Context.{u}} {x : A ⟶ X}
    {U M D T : Ordinary.{u}} {P : δ X ⟶ D} {d : M ⟶ U} {z : δ A ⟶ T}
    {f : T ⟶ M} {g : D ⟶ U} {q : T ⟶ D} {π : B ⟶ K} {r : Y ⟶ B}
    {y : B ⟶ Y} {a : A ⟶ L} {b : X ⟶ A} {l : L ⟶ K} {m : A ⟶ B} {n : X ⟶ Y}
    {hy : y ≫ r = 𝟙 _} {R : Rule π r y hy d}
    (S : Instance R a b x l m n f g P q z)

variable {D' T' : Ordinary.{u}} {P' : δ X ⟶ D'} {z' : δ A ⟶ T'}
    {f' : T' ⟶ M} {g' : D' ⟶ U} {q' : T' ⟶ D'}
    (S' : Instance R a b x l m n f' g' P' q' z')
    (h : IsPullback m a π l) (k : IsPullback n b r m)
    (c : IsPullback f q d g)
    {i : D' ⟶ D} {j : T' ⟶ T} (w : j ≫ q = q' ≫ i)
    (u : i ≫ g = g') (v : j ≫ f = f') (p : P' ≫ i = P) (t : z' ≫ j = z)

include h k c w u v p t in
theorem compare :
    S'.parameter = S.parameter ∧ S'.firstMap = S.firstMap ∧ S'.pathMap = S.pathMap ∧
    S'.value ≫ j = S.value ∧ S'.beta.post j = S.beta := by
  have e : P' ≫ g' = P ≫ g := by rw [← u, ← Category.assoc, p]
  have a₀ : z' ≫ f' = z ≫ f := by rw [← v, ← Category.assoc, t]
  have a₁ := S'.images S h k e a₀
  refine ⟨S'.parameter_unique S h k e a₀, S'.first_unique S h k e a₀,
    S'.path_unique S h k e a₀, c.hom_ext ?_ ?_, ?_⟩
  · rw [Category.assoc, v, a₁.1]
  · rw [Category.assoc, w, ← Category.assoc, S'.over, p, S.over]
  · have b₁ : (S'.beta.post j).post f = S.beta.post f := by
      change S'.beta.post (j ≫ f) = _
      rw [v, a₁.2]
    have b₂ : (S'.beta.post j).post q = S.beta.post q := by
      change S'.beta.post (j ≫ q) = _
      rw [w]
      change (S'.beta.post q').post i = _
      rw [show S'.beta.post q' = _ from Line.ext S'.vertical,
        show S.beta.post q = _ from Line.ext S.vertical]
      exact congrArg Line.const ((Category.assoc _ _ _).trans (congrArg (delta x ≫ ·) p))
    have hb : (S'.beta.post j).traceMap = S.beta.traceMap := by
      apply c.hom_ext
      · exact congrArg Line.traceMap b₁
      · exact congrArg Line.traceMap b₂
    exact congrArg Line.fromTrace hb

include h k c in
theorem unique (G : Instance R a b x l m n f g P q z) :
    G.parameter = S.parameter ∧ G.firstMap = S.firstMap ∧ G.pathMap = S.pathMap ∧
    G.value = S.value ∧ G.beta = S.beta := by
  obtain ⟨i, j, l, t, w⟩ := S.compare G h k c (i := 𝟙 _) (j := 𝟙 _)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    (Category.id_comp _) (Category.id_comp _) (Category.comp_id _) (Category.comp_id _)
  exact ⟨i, j, l, (Category.comp_id _).symm.trans t, w⟩

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance
