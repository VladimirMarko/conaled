import SquareKit.Internal.Cubical.SmoothCongAction

/-! Compare the lifts at an arbitrary composite with the maps used by
the naturality induction. Inspect a free path argument after specialization. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCongMap
open SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax PathCode Fiber
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {A B C : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K} {r : C ⟶ δ K} {s t v : K ⟶ F.codes}
    {f : A ⟶ F.total} {g : B ⟶ F.total} {l : C ⟶ F.total}
    {h : IsPullback f p F.family (delta s)} {k : IsPullback g q F.family (delta t)}
    {o : IsPullback l r F.family (delta v)}
    (X : Fiber Z h) (Y : Fiber Z k) {m : A ⟶ B}

variable (W : Fiber Z o) {n : B ⟶ C} (a : m ≫ q = p) (b : n ≫ r = q)

theorem composite_maps (H : Fiber.Naturality X W (m ≫ n)) :
    H.toMap.path = (X.map Y a).path ≫ (Y.map W b).path ∧
    H.toMap.boxed = (X.map Y a).boxed ≫ (Y.map W b).boxed ∧
    H.toMap.decoded = (X.map Y a).decoded ≫ (Y.map W b).decoded := by
  rw [Subsingleton.elim H.toMap ((X.map Y a).comp (Y.map W b))]
  exact ⟨Map.path_comp _ _, Map.boxed_comp _ _, Map.decoded_comp _ _⟩

theorem identity_maps (H : Fiber.Naturality X X (𝟙 A)) :
    H.toMap.path = 𝟙 _ ∧ H.toMap.boxed = 𝟙 _ ∧ H.toMap.decoded = 𝟙 _ := by
  rw [Subsingleton.elim H.toMap (Map.identity X)]
  exact ⟨Map.path_id X, Map.boxed_id X, Map.decoded_id X⟩

variable {T : Ordinary.{u+1}}

theorem projected (z : T ⟶ paths X.t X.ends)
    (w : T ⟶ paths (display X.t) (introEnds X.t X.ends)) :
    (Vertical.eval (z ≫ (X.map Y a).path)).post (Y.j ≫ Y.l) =
      (Vertical.eval z).post ((X.j ≫ X.l) ≫ m) ∧
    (Vertical.eval (w ≫ (X.map Y a).decoded)).post (Flat.change Y.M.square ≫ Flat.change Y.first) =
      (Vertical.eval w).post ((Flat.change X.M.square ≫ Flat.change X.first) ≫
        onMap (show m ≫ q = p ≫ delta (𝟙 K) from a.trans (Category.comp_id _).symm)) :=
  ⟨(X.map Y a).evaluate z, (X.map Y a).evaluate_flat w⟩

end Examples.SmoothCongMap

namespace Examples.SmoothCongMap
open SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax PathCode Fiber
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K L : SquareKit.Cubical.Presheaf.Context.{u+1}} {A B A' B' : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s : L ⟶ F.codes} {f : B ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} {σ : K ⟶ L} {m : A ⟶ B}
    (k : IsPullback m p q (delta σ)) (Y : Fiber Z h)

variable {k Y} {X : Fiber Z (composite k h)}
    {p' : A' ⟶ δ K} {q' : B' ⟶ δ L} {s' : L ⟶ F.codes} {f' : B' ⟶ F.total}
    {h' : IsPullback f' q' F.family (delta s')} {m' : A' ⟶ B'}
    {k' : IsPullback m' p' q' (delta σ)} {X' : Fiber Z (composite k' h')} {Y' : Fiber Z h'}
    (C : Fiber.Change k X Y) (R : Fiber.Change k' X' Y')
    {a : A ⟶ A'} {b : B ⟶ B'} {H : Naturality Y Y' b}
    (W : AtFunction C R a H) (ha : a ≫ p' = p)

theorem specialized {T : Ordinary.{u+1}} (z : T ⟶ space (proj X.t X.ends)) :
    let S := X.map X' ha
    (W.line.reindex z).atEnd false = z ≫ X.U.decode ≫ S.decoded ∧
    (W.line.reindex z).atEnd true = z ≫ S.boxed ≫ X'.U.decode ∧
    (W.line.reindex z).post (onTarget R.right R.ends) =
      H.run.line.reindex (z ≫ onSource C.right C.ends X.M.over Y.M.over) := by
  intro S
  obtain ⟨x, y⟩ := W.at_map S
  exact ⟨congrArg (z ≫ ·) x, congrArg (z ≫ ·) y, congrArg (fun L => Line.reindex L z) W.restrict⟩

end Examples.SmoothCongMap
