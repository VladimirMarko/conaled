import SquareKit.Internal.Cubical.SmoothCohereChange

/-! Restrict the naturality line along a commuting square of endpoint changes. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical
universe u
section
variable {K L J N : Context.{u}} {A B C D : Ordinary.{u}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {r : C ⟶ δ J} {t : D ⟶ δ N}
    {s : K ⟶ L} {u : J ⟶ N} {i : K ⟶ J} {j : L ⟶ N}
    {f : A ⟶ B} {g : C ⟶ D} {m : A ⟶ C} {n : B ⟶ D}
    (hf : f ≫ q = p ≫ delta s) (hg : g ≫ t = r ≫ delta u)
    (hm : m ≫ r = p ≫ delta i) (hn : n ≫ t = q ≫ delta j)
    (v : s ≫ j = i ≫ u) (w : f ≫ n = m ≫ g)

include v w in
theorem onMap_commute : onMap hf ≫ onMap hn = onMap hm ≫ onMap hg := by
  rw [← onMap_comp, ← onMap_comp]
  have e {l l' : K ⟶ N} {z z' : A ⟶ D} (a : z ≫ t = p ≫ delta l)
      (b : z' ≫ t = p ≫ delta l') (x : l = l') (y : z = z') : onMap a = onMap b := by
    subst z' l'
    rfl
  exact e _ _ v w

end

variable {K L J N : Context.{u+1}} {A B C D : Ordinary.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {r : C ⟶ δ J} {t : D ⟶ δ N}
    {s : K ⟶ L} {u : J ⟶ N} {i : K ⟶ J} {j : L ⟶ N}
    {f : A ⟶ B} {g : C ⟶ D} {m : A ⟶ C} {n : B ⟶ D}
    (hf : f ≫ q = p ≫ delta s) (hg : g ≫ t = r ≫ delta u)
    (hm : m ≫ r = p ≫ delta i) (hn : n ≫ t = q ≫ delta j)
    (v : s ≫ j = i ≫ u) (w : f ≫ n = m ≫ g)
    {a : Bool → (δ K ⟶ A)} {b : Bool → (δ L ⟶ B)}
    {c : Bool → (δ J ⟶ C)} {d : Bool → (δ N ⟶ D)}
    (kf : ∀ l, a l ≫ f = delta s ≫ b l) (kg : ∀ l, c l ≫ g = delta u ≫ d l)
    (km : ∀ l, a l ≫ m = delta i ≫ c l) (kn : ∀ l, b l ≫ n = delta j ≫ d l)

include v w in
theorem pathMap_commute :
    pathMap hf kf ≫ pathMap hn kn = pathMap hm km ≫ pathMap hg kg := by
  have e {l l' : K ⟶ N} {z z' : A ⟶ D} (x : z ≫ t = p ≫ delta l)
      (y : z' ≫ t = p ≫ delta l') (b : ∀ o, a o ≫ z = delta l ≫ d o)
      (b' : ∀ o, a o ≫ z' = delta l' ≫ d o) (r : l = l') (s : z = z') :
      pathMap x b = pathMap y b' := by
    subst z' l'
    rfl
  have x : (f ≫ n) ≫ t = p ≫ delta (s ≫ j) := by
    erw [Category.assoc, hn, ← Category.assoc, hf, Category.assoc]
  have y : (m ≫ g) ≫ t = p ≫ delta (i ≫ u) := by
    erw [Category.assoc, hg, ← Category.assoc, hm, Category.assoc]
  exact (pathMap_comp hf kf hn kn rfl x (endpoints kf kn)).symm.trans
    ((e x y (endpoints kf kn) (endpoints km kg) v w).trans
      (pathMap_comp hm km hg kg rfl y (endpoints km kg)))


variable (l : IsPullback m p r (delta i)) (o : IsPullback n q t (delta j))
    (ha : ∀ k, a k ≫ p = 𝟙 _) (hb : ∀ k, b k ≫ q = 𝟙 _)
    (hc : ∀ k, c k ≫ r = 𝟙 _) (hd : ∀ k, d k ≫ t = 𝟙 _)
    {x : space (proj p a) ⟶ paths (display p) (introEnds p a)}
    {y : space (proj q b) ⟶ paths (display q) (introEnds q b)}
    {z : space (proj r c) ⟶ paths (display r) (introEnds r c)}
    {e : space (proj t d) ⟶ paths (display t) (introEnds t d)}
    {X : VerticalInverse (source p a) (target p a) x}
    {Y : VerticalInverse (source q b) (target q b) y}
    {Z : VerticalInverse (source r c) (target r c) z}
    {E : VerticalInverse (source t d) (target t d) e}
    (a' : Z.Restricts X (onSource l km ha hc) (onTarget l km))
    (b' : E.Restricts Y (onSource o kn hb hd) (onTarget o kn))

include v w a' b' in
theorem natural_change {H : Line (space (proj r c)) (paths (display t) (introEnds t d))}
    (A' : H.Above (target t d) (Line.const (source r c ≫ delta u)))
    (B' : H.atEnd false = z ≫ mapBoxPath hg kg)
    (C' : H.atEnd true = mapPathBox hg kg ≫ e) :
    ∃ L : Line (space (proj p a)) (paths (display q) (introEnds q b)),
      L.Above (target q b) (Line.const (source p a ≫ delta s)) ∧
      L.atEnd false = x ≫ mapBoxPath hf kf ∧ L.atEnd true = mapPathBox hf kf ≫ y ∧
      L.post (onTarget o kn) = H.reindex (onSource l km ha hc) := by
  have r₁ : mapBoxPath hf kf ≫ onTarget o kn = onTarget l km ≫ mapBoxPath hg kg :=
    pathMap_commute (onMap_over hf) (onMap_over hg) (square l).w (square o).w v
      (onMap_commute hf hg l.w o.w v w)
      (mapped_ends hf kf) (mapped_ends hg kg) (change_ends l km) (change_ends o kn)
  have r₂ : mapPathBox hf kf ≫ onSource o kn hb hd = onSource l km ha hc ≫ mapPathBox hg kg :=
    onMap_commute (pathMap_over hf kf) (pathMap_over hg kg)
      (pathMap_over l.w km) (pathMap_over o.w kn) v (pathMap_commute hf hg l.w o.w v w kf kg km kn)
  refine pull_join (target_square o kn hb hd) ?_ ?_ ?_ ?_ ?_ A' B' C'
  · erw [← Category.assoc, (source_square l km ha hc).w, Category.assoc, Category.assoc]
    exact congrArg (source p a ≫ ·) (congrArg delta v.symm)
  · erw [Category.assoc, mapBoxPath, pathMap_over, ← Category.assoc, X.over]
    rfl
  · erw [Category.assoc, Y.over]
    exact onMap_over _
  · erw [Category.assoc, r₁, ← Category.assoc, a'.forward, Category.assoc]
  · erw [Category.assoc, b'.forward, ← Category.assoc, r₂, Category.assoc]


section
variable {X Y Z U V W D E M : Ordinary.{u}}
    {p : X ⟶ U} {q : Y ⟶ V} {r : Z ⟶ W}
    {f : X ⟶ Y} {g : Y ⟶ Z} {s : U ⟶ V} {t : V ⟶ W}
    {i : D ⟶ E} {j : E ⟶ M} {a : D ⟶ U}
    {L L' : Line D X} {H : Line E Y} {R : Line M Z}

theorem pull_join_paste (h : IsPullback f p q s) (k : IsPullback g q r t)
    (l : L.Above p (Line.const a)) (l' : L'.Above p (Line.const a))
    (x : L.post f = H.reindex i) (y : H.post g = R.reindex j)
    (z : L'.post (f ≫ g) = R.reindex (i ≫ j)) : L = L' := by
  have u : L.post (f ≫ g) = R.reindex (i ≫ j) :=
    (congrArg (fun K => Line.post K g) x).trans (congrArg (fun K => Line.reindex K i) y)
  apply Line.ext
  intro X I b t
  exact Types.ext_of_isPullback (((h.paste_horiz k).app X).app I)
    (congrArg (fun K => Line.val K b t) (u.trans z.symm)) ((l b t).trans (l' b t).symm)
end
end SquareKit.Cubical.SmoothModes.Flat
