import SquareKit.Internal.Cubical.SmoothUniformJ

/-! Check the path and square after a filled parameter extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCrispTriple
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Flat Recenter Crisp
universe u
variable {K L : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K} {q : B ⟶ δ (A.obj here)}
    {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)

include P s in
theorem parameters {σ : L ⟶ K} {G : Composition (delta σ)} (hg : G.Lawful) :
    let π := delta (Marked.projection p q a)
    let k := IsPullback.of_hasPullback π (delta σ)
    let y := k.lift (delta σ ≫ delta M.reflIndex) (𝟙 _) (by
      erw [Category.assoc, Category.id_comp, show delta M.reflIndex ≫ π = 𝟙 _ from congrArg delta M.diagonal,
        Category.comp_id]
      rfl)
    ∃ (c : Extension (Flat.box p) (Flat.source q a))
      (D : Presentation π (delta M.reflIndex) (Flat.inner c) (c.display ≫ Flat.display p))
      (i : pullback π (delta σ) ⟶ pullback (c.display ≫ Flat.display p) (delta σ))
      (E : Presentation (pullback.snd _ _) y i (pullback.snd _ _)),
      IsPullback i (pullback.fst _ _) (pullback.fst _ _) (Flat.inner c) ∧
      E.center.path.post (pullback.fst _ _) = D.center.path.reindex (pullback.fst _ _) ∧
      E.center.square.post (pullback.fst _ _) = D.center.square.reindex (cylinderMap (delta σ)) := by
  intro π k y
  let E := Pair.instanceAt (M.square.paste_horiz (Decoding.classifyLocal s P).square) M.over Pair.localRule
  obtain ⟨c, D, _, _, _⟩ := M.present P s E.inverse
  obtain ⟨i, B, h, w, v⟩ := D.pull (IsPullback.of_hasPullback _ (delta σ)) k
    (show y ≫ pullback.snd _ _ = 𝟙 _ from k.lift_snd _ _ _) (k.lift_fst _ _ _) hg
  exact ⟨c, D, i, B, h, w, v⟩

example : Crisp.Identity.HasRules Decoding.localMap.{u} := Crisp.Identity.generic

end Examples.SmoothCrispTriple
