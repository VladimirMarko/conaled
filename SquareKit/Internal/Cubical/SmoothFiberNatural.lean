import SquareKit.Internal.Cubical.SmoothFiberRestriction

/-! Change the actual naturality line at a square of functions.
The two endpoint squares follow from the square of functions. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.Change
open CategoryTheory Limits IndexedTree Points StageFilling Vertical Mixed Flat Recenter
universe u

private theorem commute {A B C D W X Y T : Ordinary.{u}}
    {p : W ⟶ δ (A.obj here)} {q : X ⟶ δ (B.obj here)}
    {r : Y ⟶ δ (C.obj here)} {t : T ⟶ δ (D.obj here)}
    {i : W ⟶ A} {j : X ⟶ B} {l : Y ⟶ C} {o : T ⟶ D}
    {V : Ordinary.{u}} {d : D ⟶ V} {v : δ (D.obj here) ⟶ V}
    {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ C} {e : C ⟶ D}
    {f : W ⟶ X} {g : X ⟶ T} {m : W ⟶ Y} {n : Y ⟶ T}
    (s : IsPullback o t d v) (z : a ≫ b = c ≫ e)
    (fa : f ≫ q = p ≫ delta (a.app here)) (ga : g ≫ t = q ≫ delta (b.app here))
    (ma : m ≫ r = p ≫ delta (c.app here)) (na : n ≫ t = r ≫ delta (e.app here))
    (fb : f ≫ j = i ≫ a) (gb : g ≫ o = j ≫ b) (mb : m ≫ l = i ≫ c) (nb : n ≫ o = l ≫ e) :
    f ≫ g = m ≫ n := by
  apply s.hom_ext
  · rw [Category.assoc, gb, ← Category.assoc, fb, Category.assoc, z, Category.assoc, nb,
      ← Category.assoc m, mb, Category.assoc]
  · rw [Category.assoc, ga, ← Category.assoc, fa, Category.assoc, Category.assoc m, na,
      ← Category.assoc m, ma, Category.assoc]
    exact congrArg (p ≫ ·) (congrArg delta (NatTrans.congr_app z here))

variable {F : FlatCodes.{u+1}} {N : PathCode F} {E : N.InductionAt} {D : N.Decoder E}
    {Z : Leaf D} {K L : Presheaf.Context.{u+1}} {A B A' B' : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {s : L ⟶ F.codes} {f : B ⟶ F.total}
    {h : IsPullback f q F.family (delta s)} {σ : K ⟶ L} {m : A ⟶ B}
    {k : IsPullback m p q (delta σ)} {X : Fiber Z (composite k h)} {Y : Fiber Z h}
    {p' : A' ⟶ δ K} {q' : B' ⟶ δ L} {s' : L ⟶ F.codes} {f' : B' ⟶ F.total}
    {h' : IsPullback f' q' F.family (delta s')} {m' : A' ⟶ B'}
    {k' : IsPullback m' p' q' (delta σ)} {X' : Fiber Z (composite k' h')} {Y' : Fiber Z h'}
    (C : Change k X Y) (R : Change k' X' Y')
    {a : A ⟶ A'} {b : B ⟶ B'} (ha : a ≫ p' = p) (z : a ≫ m' = m ≫ b)
    {w : Y.B ⟶ Y'.B} {u : Y.C ⟶ Y'.C} (v : u ≫ Y'.t = Y.t ≫ delta (w.app here))
    (e : ∀ j, Y.ends j ≫ u = delta (w.app here) ≫ Y'.ends j)
    (l : w ≫ Y'.q = Y.q ≫ delta (b.app here)) (r : w ≫ Y'.l = Y.l ≫ b)
    (t : u ≫ Y'.j = Y.j ≫ w)
    {H : Line (space (proj Y.t Y.ends)) (paths (Flat.display Y'.t) (introEnds Y'.t Y'.ends))}
    (o : H.Above (Flat.target Y'.t Y'.ends) (Line.const (source Y.t Y.ends ≫ delta (w.app here))))
    (d : H.atEnd false = Y.U.decode ≫ mapBoxPath v e)
    (g : H.atEnd true = mapPathBox v e ≫ Y'.U.decode)

include ha z l r t v in
theorem lift_square_first :
    ∃ (i : X.B ⟶ X'.B) (j : X.C ⟶ X'.C) (_ : j ≫ X'.t = X.t ≫ delta (i.app here))
      (_ : ∀ n, X.ends n ≫ j = delta (i.app here) ≫ X'.ends n),
      i ≫ X'.q = X.q ≫ delta (a.app here) ∧
      i ≫ X'.l = X.l ≫ a ∧ j ≫ X'.j = X.j ≫ i ∧ i ≫ R.i = C.i ≫ w ∧ j ≫ R.u = C.u ≫ u ∧
      X.x ≫ i = delta (a.app here) ≫ X'.x := by
  obtain ⟨i, a₀, a₁⟩ := lift_map X.first X'.first ha (NatTrans.congr_app ha here)
  have a₂ := X.map_point X' a₀ a₁
  obtain ⟨j, y, x, b₁⟩ := lift_endpoints X.M.square X'.M.square X.M.over X'.M.over X.M.left X.M.right
    X'.M.left X'.M.right a₀ a₂
  have j₀ := commute Y'.first z a₀ R.first.w C.first.w l a₁ R.lift C.lift r
  have j₁ := commute Y'.M.square j₀ y R.right.w C.right.w v b₁ R.second C.second t
  exact ⟨i, j, y, x, a₀, a₁, b₁, j₀, j₁, a₂⟩

include ha z l r t v in
theorem lift_square :
    ∃ (i : X.B ⟶ X'.B) (j : X.C ⟶ X'.C) (_ : j ≫ X'.t = X.t ≫ delta (i.app here))
      (_ : ∀ n, X.ends n ≫ j = delta (i.app here) ≫ X'.ends n),
      i ≫ X'.l = X.l ≫ a ∧ j ≫ X'.j = X.j ≫ i ∧ i ≫ R.i = C.i ≫ w ∧ j ≫ R.u = C.u ≫ u ∧
      X.x ≫ i = delta (a.app here) ≫ X'.x := by
  obtain ⟨i, j, y, x, _, H⟩ := C.lift_square_first R ha z v l r t
  exact ⟨i, j, y, x, H⟩

include ha z l r t o d g in
theorem natural :
    ∃ (i : X.B ⟶ X'.B) (j : X.C ⟶ X'.C) (y : j ≫ X'.t = X.t ≫ delta (i.app here))
      (x : ∀ n, X.ends n ≫ j = delta (i.app here) ≫ X'.ends n)
      (J : Line (space (proj X.t X.ends)) (paths (Flat.display X'.t) (introEnds X'.t X'.ends))),
      i ≫ X'.l = X.l ≫ a ∧ j ≫ X'.j = X.j ≫ i ∧ i ≫ R.i = C.i ≫ w ∧ j ≫ R.u = C.u ≫ u ∧
      J.Above (Flat.target X'.t X'.ends) (Line.const (source X.t X.ends ≫ delta (i.app here))) ∧
      J.atEnd false = X.U.decode ≫ mapBoxPath y x ∧ J.atEnd true = mapPathBox y x ≫ X'.U.decode ∧
      J.post (onTarget R.right R.ends) = H.reindex (onSource C.right C.ends X.M.over Y.M.over) := by
  obtain ⟨i, j, y, x, a₁, b₁, j₀, j₁, _⟩ := C.lift_square R ha z v l r t
  obtain ⟨J, hJ⟩ := natural_change y v (NatTrans.congr_app j₀ here) j₁ x e C.ends R.ends
    C.right R.right X.M.over X'.M.over Y.M.over Y'.M.over C.laws R.laws o d g
  exact ⟨i, j, y, x, J, a₁, b₁, j₀, j₁, hJ⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.PathCode.Fiber.Change
