import SquareKit.Internal.Cubical.SmoothInstanceChange

/-! Apply the same rule afresh after a cartesian change of inputs
and a pullback of the target. Use the induced classifier. -/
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

variable (h : IsPullback m a π l) (k : IsPullback n b r m) (c : IsPullback f q d g)
    {A' X' L' : Context.{u+1}} {a' : A' ⟶ L'} {b' : X' ⟶ A'} {x' : A' ⟶ X'}
    {s : L' ⟶ L} {i : A' ⟶ A} {j : X' ⟶ X}
    (h' : IsPullback i a' a s) (k' : IsPullback j b' b i)
    (ex : x ≫ n = m ≫ y) (hx : x' ≫ b' = 𝟙 _) (e : x' ≫ j = i ≫ x)
    {D' T' : Ordinary.{u+1}} {P' : δ X' ⟶ D'} {z' : δ A' ⟶ T'}
    {q' : T' ⟶ D'} {v : T' ⟶ T} {w : D' ⟶ D} (t : IsPullback v q' q w)
    (p : P' ≫ w = delta j ≫ P) (o : z' ≫ v = delta i ≫ z)
    (a₀ : z' ≫ q' = delta x' ≫ P')

include h k c h' k' e t p o in
theorem compare_target
    (G : Instance R a' b' x' (s ≫ l) (i ≫ m) (j ≫ n) (v ≫ f) (w ≫ g) P' q' z') :
    G.parameter = s ≫ S.parameter ∧ G.firstMap = i ≫ S.firstMap ∧ G.pathMap = j ≫ S.pathMap ∧
    G.value ≫ v = delta j ≫ S.value ∧ G.beta.post v = S.beta.reindex (delta i) :=
  (AtType.restrict S h' k' e).compare G (h'.paste_horiz h) (k'.paste_horiz k) c t.w rfl rfl p o

include h k c h' k' ex hx e t p o a₀ in
theorem specialize_target :
    ∃ G : Instance R a' b' x' (s ≫ l) (i ≫ m) (j ≫ n) (v ≫ f) (w ≫ g) P' q' z',
      G.parameter = s ≫ S.parameter ∧ G.firstMap = i ≫ S.firstMap ∧ G.pathMap = j ≫ S.pathMap ∧
      G.value ≫ v = delta j ≫ S.value ∧ G.beta.post v = S.beta.reindex (delta i) := by
  have t' := t.paste_horiz c
  have y' : x' ≫ j ≫ n = (i ≫ m) ≫ y := by
    rw [← Category.assoc, e, Category.assoc, ex, Category.assoc]
  have u₀ : (z' ≫ v ≫ f) ≫ d = delta x' ≫ P' ≫ w ≫ g := by
    rw [Category.assoc, t'.w, ← Category.assoc, a₀, Category.assoc]
  obtain ⟨G⟩ := instantiate t' a₀ R
    (specialize hy (h'.paste_horiz h) (k'.paste_horiz k) hx y' u₀ R)
  exact ⟨G, S.compare_target h k c h' k' e t p o G⟩

def OnFiber (s : L' ⟶ L) (i : A' ⟶ A) (j : X' ⟶ X)
    (a' : A' ⟶ L') (b' : X' ⟶ A') (x' : A' ⟶ X') : Prop :=
  let w := delta j ≫ P
  let v := pullback.fst q w
  let q' := pullback.snd q w
  ∃ (z' : δ A' ⟶ pullback q w)
    (G : Instance R a' b' x' (s ≫ l) (i ≫ m) (j ≫ n) (v ≫ f) (w ≫ g) (𝟙 _) q' z'),
    z' ≫ v = delta i ≫ z ∧ z' ≫ q' = delta x' ∧
    G.parameter = s ≫ S.parameter ∧ G.firstMap = i ≫ S.firstMap ∧ G.pathMap = j ≫ S.pathMap ∧
    G.value ≫ v = delta j ≫ S.value ∧ G.beta.post v = S.beta.reindex (delta i)

include h k c h' k' ex hx e in
theorem on_fiber : S.OnFiber s i j a' b' x' := by
  have zq : z ≫ q = delta x ≫ P :=
    (congrArg (· ≫ q) S.finish.symm).trans (Line.Above.atEnd S.vertical true)
  have sq : (delta i ≫ z) ≫ q = delta x' ≫ delta j ≫ P := by
    rw [Category.assoc, zq, ← Category.assoc, ← Category.assoc]
    exact congrArg (fun u => delta u ≫ P) e.symm
  let z' := pullback.lift (delta i ≫ z) (delta x') sq
  have v₁ : z' ≫ pullback.fst _ _ = delta i ≫ z := pullback.lift_fst _ _ _
  have v₂ : z' ≫ pullback.snd _ _ = delta x' := pullback.lift_snd _ _ _
  obtain ⟨G, H⟩ := S.specialize_target h k c h' k' ex hx e
    (IsPullback.of_hasPullback q (delta j ≫ P)) (Category.id_comp _) v₁
    (v₂.trans (Category.comp_id _).symm)
  exact ⟨z', G, v₁, v₂, H⟩

end SquareKit.Cubical.SmoothModes.Crisp.Diagonal.Instance

namespace SquareKit.Cubical.SmoothModes.Crisp.AtType
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Mixed Decoding
universe u
variable {A X L : Context.{u+1}} {a : A ⟶ L} {b : X ⟶ A} {x : A ⟶ X}
    {E : AtType a b x} {T D : Ordinary.{u+1}} {q : T ⟶ D} {P : δ X ⟶ D} {z : δ A ⟶ T}
    {Q : LocalOperations q} {small : SmallFibers.{u+1,u} q} (S : E.Result Q small P z)
    {A' X' L' : Context.{u+1}} {a' : A' ⟶ L'} {b' : X' ⟶ A'} {x' : A' ⟶ X'}
    {s : L' ⟶ L} {i : A' ⟶ A} {j : X' ⟶ X}
    (h : IsPullback i a' a s) (k : IsPullback j b' b i)
    (hx : x' ≫ b' = 𝟙 _) (e : x' ≫ j = i ≫ x)

include h k hx e in
theorem at_fiber : S.OnFiber s i j a' b' x' :=
  S.on_fiber E.first E.rest (classifyLocal small Q).square h k E.natural hx e

def Stable (s : L' ⟶ L) (i : A' ⟶ A) (j : X' ⟶ X)
    (a' : A' ⟶ L') (b' : X' ⟶ A') (x' : A' ⟶ X') : Prop :=
  ∀ G : Diagonal.Instance E.rule a' b' x' (s ≫ E.l) (i ≫ E.m) (j ≫ E.n)
      (classifyLocal small Q).map (classifyLocal small Q).code (delta j ≫ P) q (delta i ≫ z),
    G.parameter = s ≫ S.parameter ∧ G.firstMap = i ≫ S.firstMap ∧ G.pathMap = j ≫ S.pathMap ∧
    G.value = delta j ≫ S.value ∧ G.beta = S.beta.reindex (delta i)

include h k e in
theorem reapply : Stable S s i j a' b' x' := fun G =>
  (restrict S h k e).unique (h.paste_horiz E.first) (k.paste_horiz E.rest)
    (classifyLocal small Q).square G

def AtName (s : L' ⟶ L) : Prop :=
  let i := pullback.fst a s
  let j := pullback.fst b i
  let a' := pullback.snd a s
  let b' := pullback.snd b i
  ∃ x' : pullback a s ⟶ pullback b i,
    x' ≫ b' = 𝟙 _ ∧ x' ≫ j = i ≫ x ∧ Stable S s i j a' b' x' ∧ S.OnFiber s i j a' b' x'

theorem at_name (s : L' ⟶ L) : AtName S s := by
  let i := pullback.fst a s
  let x' := pullback.lift (i ≫ x) (𝟙 _) (show (i ≫ x) ≫ b = 𝟙 _ ≫ i by
    rw [Category.assoc, E.diagonal, Category.comp_id, Category.id_comp])
  have e : x' ≫ pullback.fst b i = i ≫ x := pullback.lift_fst _ _ _
  have hx : x' ≫ pullback.snd b i = 𝟙 _ := pullback.lift_snd _ _ _
  let h := IsPullback.of_hasPullback a s
  let k := IsPullback.of_hasPullback b i
  exact ⟨x', hx, e, reapply S h k e, at_fiber S h k hx e⟩

end SquareKit.Cubical.SmoothModes.Crisp.AtType
