import SquareKit.Internal.Cubical.SmoothBoxPath

/-! Classify a path with substituted starting point by its endpoint
and its path argument. Apply the selected box-path branch there. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Marked
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K L J : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) {π : K ⟶ L} (E : AtType π (projection p q a) M.reflIndex)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (c : Extension (Flat.box p) (source q a))
    {b : δ K ⟶ M.boxPaths.total} (R : M.Branch E P s c b)
    {j : J ⟶ K} (H : Line (δ J) A) (o : H.Above p (Line.const (delta j)))
    (l : H.atEnd false = delta j ≫ x)

include M o l in
theorem argument :
    ∃ z : δ J ⟶ paths q a, z ≫ proj q a = raw.map (H.atEnd true) ∧
      (Vertical.eval z).post m = H := by
  let y := H.atEnd true
  have h : raw.map y ≫ delta (p.app here) = delta j :=
    (raw.map_comp y p).symm.trans (congrArg raw.map (Line.Above.atEnd o true))
  obtain ⟨G, g, v⟩ := Line.pullback M.square H (Line.const (raw.map y))
    ((show H.post p = Line.const (delta j) from Line.ext o).trans (congrArg Line.const h.symm))
  have t (k) : G.atEnd k = raw.map y ≫ a k := by
    apply M.square.hom_ext
    · have e : G.atEnd k ≫ m = H.atEnd k := congrArg (fun W => Line.atEnd W k) g
      erw [e, Category.assoc]
      cases k
      · erw [l, M.left, ← Category.assoc, h]
        rfl
      · erw [M.right]
        exact (Flat.raw_eval y).symm
    · erw [Category.assoc, M.over, Category.comp_id]
      exact congrArg (fun W => Line.atEnd W k) v
  let z := abstractPath (raw.map y) G (fun a b => congrArg (fun W => Line.val W a b) v) t
  refine ⟨z, rfl, ?_⟩
  unfold z
  erw [eval_abstractPath, g]

def boxed (z : δ J ⟶ paths q a) := M.boxPaths.line (raw.map z ≫ R.value)

include o l in
theorem boxed_laws {z : δ J ⟶ paths q a} (e : z ≫ proj q a = raw.map (H.atEnd true)) :
    let T := M.boxed E P s c R z
    T.Above (Flat.display p) (Line.const (delta j)) ∧
      ∀ k, T.atEnd k = introMap p (H.atEnd k) := by
  let y := H.atEnd true
  have h : raw.map y ≫ delta (p.app here) = delta j :=
    (raw.map_comp y p).symm.trans (congrArg raw.map (Line.Above.atEnd o true))
  have t : (raw.map z ≫ R.value) ≫ M.boxPaths.display = introMap p y := by
    have r : introMap (proj q a) z ≫ source q a = raw.map y := by
      erw [introMap, Flat.box, source, Flat.display, Category.assoc, leaf_over, ← raw.map_comp, e]
      rfl
    exact (Category.assoc _ _ _).trans ((congrArg (raw.map z ≫ ·) R.over).trans
      ((congrArg (introMap (proj q a) z ≫ ·) c.unit_square.w).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Flat.box p) r))))
  have d : introMap p y ≫ Flat.display p = delta j := by
    erw [introMap, Flat.display, Flat.box, Category.assoc, leaf_over, h]
  intro T
  constructor
  · have w : T.Above (Flat.display p)
        (Line.const ((raw.map z ≫ R.value) ≫ M.boxPaths.display ≫ Flat.display p)) :=
      M.boxPaths.line_above _
    erw [← Category.assoc, t, d] at w
    exact @w
  intro k
  have w := M.boxPaths.line_end (raw.map z ≫ R.value) k
  rw [t] at w
  refine w.trans ?_
  cases k
  · change introMap p y ≫ Flat.display p ≫ introMap p x = _
    erw [← Category.assoc, d, l, introMap, introMap, raw.map_comp, Category.assoc]
    rfl
  · exact Category.comp_id _
end SquareKit.Cubical.SmoothModes.Crisp.Marked
