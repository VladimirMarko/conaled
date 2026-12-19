import SquareKit.Internal.Cubical.SmoothCongMap

/-! Congruence on paths, Flat of paths and paths of Flat. Read the
last action back on the original Flat type through both projections. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K : Presheaf.Context.{u+1}} {A B C : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ K} {r : C ⟶ δ K} {s t v : K ⟶ F.codes}
    {f : A ⟶ F.total} {g : B ⟶ F.total} {l : C ⟶ F.total}
    {h : IsPullback f p F.family (delta s)} {k : IsPullback g q F.family (delta t)}
    {o : IsPullback l r F.family (delta v)}
    (X : Fiber Z h) (Y : Fiber Z k) {m : A ⟶ B}


namespace Map
variable {X Y} {W : Fiber Z o} {n : B ⟶ C} (R : Map X Y m) (S : Map Y W n)

abbrev path := pathMap R.base R.ends
abbrev boxed := mapPathBox R.base R.ends
abbrev decoded := mapBoxPath R.base R.ends

theorem path_comp : (R.comp S).path = R.path ≫ S.path :=
  pathMap_comp R.base R.ends S.base S.ends rfl (R.comp S).base (R.comp S).ends

theorem boxed_comp : (R.comp S).boxed = R.boxed ≫ S.boxed := by
  have a {y : paths X.t X.ends ⟶ paths W.t W.ends}
      (e : y ≫ proj W.t W.ends = proj X.t X.ends ≫ delta ((R.comp S).pair.app here))
      (w : y = R.path ≫ S.path) : onMap e = R.boxed ≫ S.boxed := by
    subst y
    exact onMap_comp (pathMap_over R.base R.ends) (pathMap_over S.base S.ends)
  exact a (pathMap_over _ _) (R.path_comp S)

theorem decoded_comp : (R.comp S).decoded = R.decoded ≫ S.decoded :=
  pathMap_comp (onMap_over R.base) (mapped_ends R.base R.ends)
    (onMap_over S.base) (mapped_ends S.base S.ends) (onMap_comp R.base S.base)
    (onMap_over (R.comp S).base) (mapped_ends (R.comp S).base (R.comp S).ends)

private theorem unit_path {L : Presheaf.Context.{u+1}} {T : Ordinary.{u+1}} {d : T ⟶ δ L}
    {b : Bool → (δ L ⟶ T)} {i : T ⟶ T} (a : i ≫ d = d ≫ delta (𝟙 L))
    (e : ∀ j, b j ≫ i = delta (𝟙 L) ≫ b j) (t : i = 𝟙 _) :
    pathMap a e = 𝟙 _ := by
  subst i
  apply paths_ext
  · rw [pathMap_over, Category.id_comp]; exact Category.comp_id _
  · rw [← Category.id_comp (pathMap a e), pathMap_eval]
    rfl

variable (X)
theorem path_id : (identity X).path = 𝟙 _ :=
  unit_path (identity X).base (identity X).ends rfl

theorem boxed_id : (identity X).boxed = 𝟙 _ := by
  have a {y : paths X.t X.ends ⟶ paths X.t X.ends}
      (e : y ≫ proj X.t X.ends = proj X.t X.ends ≫ delta (𝟙 _))
      (t : y = 𝟙 _) : onMap e = 𝟙 _ := by
    subst y
    exact onMap_id _
  exact a (pathMap_over _ _) (path_id X)

theorem decoded_id : (identity X).decoded = 𝟙 _ :=
  unit_path (onMap_over (identity X).base) (mapped_ends (identity X).base (identity X).ends)
    (onMap_id _)

variable {X} {T : Ordinary.{u+1}}

theorem evaluate (z : T ⟶ paths X.t X.ends) :
    (Vertical.eval (z ≫ R.path)).post (Y.j ≫ Y.l) =
      (Vertical.eval z).post ((X.j ≫ X.l) ≫ m) := by
  rw [path, pathMap_eval]
  change (Vertical.eval z).post (R.total ≫ Y.j ≫ Y.l) = _
  rw [← Category.assoc, R.lift, Category.assoc, R.second, Category.assoc]

theorem evaluate_flat (z : T ⟶ paths (display X.t) (introEnds X.t X.ends)) :
    (Vertical.eval (z ≫ R.decoded)).post (Flat.change Y.M.square ≫ Flat.change Y.first) =
      (Vertical.eval z).post ((Flat.change X.M.square ≫ Flat.change X.first) ≫
        onMap (show m ≫ q = p ≫ delta (𝟙 K) from R.over.trans (Category.comp_id _).symm)) := by
  have h₀ := onMap_commute R.base R.first X.M.square.w Y.M.square.w
    (NatTrans.congr_app R.first here) R.lift
  have h₁ := onMap_commute R.first
    (show m ≫ q = p ≫ delta (𝟙 K) from R.over.trans (Category.comp_id _).symm)
    X.first.w Y.first.w ((NatTrans.congr_app R.over here).trans (Category.comp_id _).symm) R.second
  rw [decoded, mapBoxPath, pathMap_eval (onMap_over R.base) (mapped_ends R.base R.ends) z]
  change (Vertical.eval z).post (onMap R.base ≫ onMap Y.M.square.w ≫ onMap Y.first.w) = _
  rw [← Category.assoc, h₀, Category.assoc, h₁, ← Category.assoc]
  rfl

end Map
end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.AtFunction
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K L : Presheaf.Context.{u+1}} {A B A' B' : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s : L ⟶ F.codes} {f : B ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} {σ : K ⟶ L} {m : A ⟶ B}
    (k : IsPullback m p q (delta σ)) (Y : Fiber Z h)

variable {k Y} {X : Fiber Z (composite k h)}
    {p' : A' ⟶ δ K} {q' : B' ⟶ δ L} {s' : L ⟶ F.codes} {f' : B' ⟶ F.total}
    {h' : IsPullback f' q' F.family (delta s')} {m' : A' ⟶ B'}
    {k' : IsPullback m' p' q' (delta σ)} {X' : Fiber Z (composite k' h')} {Y' : Fiber Z h'}
    {C : Fiber.Change k X Y} {R : Fiber.Change k' X' Y'}
    {a : A ⟶ A'} {b : B ⟶ B'} {H : Naturality Y Y' b}
    (W : AtFunction C R a H) (ha : a ≫ p' = p)

def toMap : Map X X' a := ⟨ha, W.i, W.j, W.first, W.left, W.y, W.right, W.x⟩

theorem at_map (S : Map X X' a) :
    W.line.atEnd false = X.U.decode ≫ S.decoded ∧
    W.line.atEnd true = S.boxed ≫ X'.U.decode := by
  rw [Subsingleton.elim S (W.toMap S.over)]
  exact ⟨W.start, W.finish⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.AtFunction
