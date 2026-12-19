import SquareKit.Internal.Cubical.SmoothIdentityProducts

/-! Close the classified rule at the decoder and evaluate after a change of display. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothIdentityProducts
open CategoryTheory Limits SquareKit.Cubical.SmoothModes SquareKit.Cubical.Presheaf
  IndexedTree Points StageFilling Vertical Mixed Decoding Flat Crisp
universe u
variable {W A B C : Ordinary.{u+1}} {p : A ⟶ W} {q : B ⟶ δ (A.obj here)}
    {m : B ⟶ A} {r : C ⟶ δ (B.obj here)} {n : C ⟶ B}
    (h : IsPullback m q p (raw.map p ≫ Flat.eval W))
    (k : IsPullback n r q (delta (q.app here)))

def ClosedOn (p : A ⟶ W) (q : B ⟶ δ (A.obj here)) (m : B ⟶ A)
    (r : C ⟶ δ (B.obj here)) (n : C ⟶ B) : Prop :=
  ∃ x a, ∃ M : Marked q x r n a, x ≫ m = Flat.eval A ∧
    Nonempty (Diagonal.Rule (p.app here) (Marked.projection q r a) M.reflIndex M.diagonal localMap.{u}) ∧
    Identity.Products (raw.map (toUnit W)) (p.app here) (q.app here) ((proj r a).app here)
      M.reflIndex M.diagonal

include h in
theorem close (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {F : Composition (toUnit W)} (hf : F.Lawful) (u : Identity.OnSquares p q m r n) :
    ClosedOn p q m r n := by
  obtain ⟨x, a, M, e, R⟩ := u
  exact ⟨x, a, M, e, R, Identity.products h M P s hf⟩

def ClosedAt (p : A ⟶ W) : Prop :=
  let q := pullback.snd p (raw.map p ≫ Flat.eval W)
  ClosedOn p q (pullback.fst _ _) (pullback.snd q (delta (q.app here))) (pullback.fst _ _)

theorem close_at (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    {F : Composition (toUnit W)} (hf : F.Lawful) (u : Identity.HasRules p) : ClosedAt p :=
  close (IsPullback.of_hasPullback p (raw.map p ≫ Flat.eval W)) P s hf u

theorem decoder : ClosedAt localMap.{u} :=
  close_at decoderOps (universal_small (forgetPatch ≫ underlying)) localUniverse.lawful Identity.generic

variable {V D E F : Ordinary.{u+1}} {p' : D ⟶ V} {q' : E ⟶ δ (D.obj here)}
    {m' : E ⟶ D} {r' : F ⟶ δ (E.obj here)} {n' : F ⟶ E}
    (h' : IsPullback m' q' p' (raw.map p' ≫ Flat.eval V))
    {f : A ⟶ D} {g : W ⟶ V} (c : IsPullback f p p' g)

include h h' k c in
theorem change (u : ClosedOn p' q' m' r' n') :
    ∃ x a, ∃ M : Marked q x r n a, ∃ y b, ∃ N : Marked q' y r' n' b,
      ∃ (i : B ⟶ E) (j : C ⟶ F) (v : IsPullback j r r' (delta (i.app here)))
        (w : ∀ z, a z ≫ j = delta (i.app here) ≫ b z),
        IsPullback i q q' (delta (f.app here)) ∧ i ≫ m' = m ≫ f ∧ j ≫ n' = n ≫ i ∧
        Nonempty (Diagonal.Rule (p'.app here) (Marked.projection q' r' b) N.reflIndex N.diagonal localMap.{u}) ∧
        Identity.Products (raw.map (toUnit V)) (p'.app here) (q'.app here) ((proj r' b).app here)
          N.reflIndex N.diagonal ∧
        Triple.Applies (p'.app here) (q'.app here) ((proj r' b).app here) N.reflIndex N.diagonal
          (raw.map (toUnit V)) (p.app here) (Marked.projection q r a) M.reflIndex
          (f.app here) (g.app here) ((pathMap v.w w).app here) := by
  obtain ⟨y, b, N, e', R, Q⟩ := u
  obtain ⟨x, a, e, M⟩ := Triple.generic h k
  obtain ⟨i, j, v, w, s, t, o, l⟩ := Triple.apply_products h M e h' e' c N
  exact ⟨x, a, M, y, b, N, i, j, v, w, s, t, o, R, Q, l⟩

end Examples.SmoothIdentityProducts
