import SquareKit.Internal.Cubical.SmoothInstanceTarget

/-! Evaluate the changed induction at actual first and path arguments. The
graphs need only be sections of the argument pullbacks. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf
universe u
variable {A X K B Y L : Context.{u+1}} {x : A ⟶ X}
    {U M D T : Ordinary.{u+1}} {P : δ X ⟶ D} {d : M ⟶ U} {z : δ A ⟶ T}
    {f : T ⟶ M} {g : D ⟶ U} {q : T ⟶ D} {π : B ⟶ K} {r : Y ⟶ B}
    {y : B ⟶ Y} {a : A ⟶ L} {b : X ⟶ A} {l : L ⟶ K} {m : A ⟶ B} {n : X ⟶ Y}
    {hy : y ≫ r = 𝟙 _} {R : Rule π r y hy d}
    (S : Instance R a b x l m n f g P q z)

variable {C : Context.{u+1}} (s : C ⟶ L) (u : C ⟶ A) (v : C ⟶ X)

def AtArguments : Prop :=
  let i := pullback.fst a s
  let j := pullback.fst b i
  let a' := pullback.snd a s
  let b' := pullback.snd b i
  let w := delta j ≫ P
  let t := pullback.fst q w
  let q' := pullback.snd q w
  ∃ (x' : pullback a s ⟶ pullback b i) (u' : C ⟶ pullback a s) (v' : C ⟶ pullback b i)
    (z' : δ (pullback a s) ⟶ pullback q w)
    (G : Instance R a' b' x' (s ≫ l) (i ≫ m) (j ≫ n) (t ≫ f) (w ≫ g) (𝟙 _) q' z'),
      x' ≫ b' = 𝟙 _ ∧ x' ≫ j = i ≫ x ∧ u' ≫ a' = 𝟙 _ ∧ u' ≫ i = u ∧
      v' ≫ b' = u' ∧ v' ≫ j = v ∧
      (u' ≫ x') ≫ j = u ≫ x ∧ (v = u ≫ x → v' = u' ≫ x') ∧
      G.parameter = s ≫ S.parameter ∧ u' ≫ G.firstMap = u ≫ S.firstMap ∧
      v' ≫ G.pathMap = v ≫ S.pathMap ∧
      delta v' ≫ w = delta v ≫ P ∧ delta u' ≫ z' ≫ t = delta u ≫ z ∧
      delta v' ≫ G.value ≫ t = delta v ≫ S.value ∧
      (G.beta.reindex (delta u')).post t = S.beta.reindex (delta u)

variable (p : u ≫ a = s) (r₀ : v ≫ b = u)
    {x' : pullback a s ⟶ pullback b (pullback.fst a s)}
    (d₀ : x' ≫ pullback.snd _ _ = 𝟙 _) (d₁ : x' ≫ pullback.fst _ _ = pullback.fst a s ≫ x)

include p r₀ d₀ d₁ in
theorem read_fiber (H : S.OnFiber s (pullback.fst a s) (pullback.fst b (pullback.fst a s))
    (pullback.snd a s) (pullback.snd b (pullback.fst a s)) x') :
    S.AtArguments s u v := by
  let i := pullback.fst a s
  let j := pullback.fst b i
  let u' := pullback.lift u (𝟙 _) (p.trans (Category.id_comp _).symm)
  have o : u' ≫ i = u := pullback.lift_fst _ _ _
  let v' := pullback.lift v u' (r₀.trans o.symm)
  have t : v' ≫ j = v := pullback.lift_fst _ _ _
  have l₀ : (u' ≫ x') ≫ j = u ≫ x := by rw [Category.assoc, d₁, ← Category.assoc, o]
  obtain ⟨z', G, a₀, _, b₀, c₀, e₀, f₀, g₀⟩ := H
  refine ⟨x', u', v', z', G, d₀, d₁, pullback.lift_snd _ _ _, o, pullback.lift_snd _ _ _, t,
    l₀, ?_, b₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro eq
    apply pullback.hom_ext
    · exact t.trans (eq.trans l₀.symm)
    · rw [Category.assoc, d₀, Category.comp_id]
      exact pullback.lift_snd _ _ _
  · rw [c₀, ← Category.assoc, o]
  · rw [e₀, ← Category.assoc, t]
  · exact congrArg (fun k => delta k ≫ P) t
  · rw [a₀]
    exact congrArg (fun k => delta k ≫ z) o
  · rw [f₀]
    exact congrArg (fun k => delta k ≫ S.value) t
  · exact (congrArg (fun L => Line.reindex L (delta u')) g₀).trans
      (congrArg (fun k => S.beta.reindex (delta k)) o)

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance
