import SquareKit.Internal.Cubical.SmoothMarkedArgument

/-! Lift a homotopy into the family at the generic first point.
Extend its image by the given branch through the ordinary Flat match. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K : Context.{u+1}} {A D B C : Ordinary.{u+1}} {p : A ⟶ δ K} {d : D ⟶ δ K}
    {q : B ⟶ δ (D.obj here)} {n : B ⟶ D} {x : δ (D.obj here) ⟶ B}
    (e : IsPullback n q d (delta (d.app here))) (y : x ≫ n = Flat.eval D)
    {t : C ⟶ δ (B.obj here)} {m : C ⟶ B} {a : Bool → (δ (B.obj here) ⟶ C)}
    (M : Marked q x t m a) (E : AtType (d.app here) (Marked.projection q t a) M.reflIndex)
    (Q : LocalOperations d) (s : SmallFibers.{u+1,u} d)
    (c : Extension (Flat.box q) (source t a))
    {b : δ (D.obj here) ⟶ M.boxPaths.total} (R : M.Branch E (Q.pull e) (SmallFibers.pull s e) c b)
    {f g : A ⟶ D} (hf : f ≫ d = p) (hg : g ≫ d = p)
    (L : Line A D) (o : L.Above d (Line.const p))
    (l : L.atEnd false = f) (r : L.atEnd true = g)

include e hf o l y in
theorem lift_homotopy (hx : x ≫ q = 𝟙 _) :
    ∃ U : Line (δ (A.obj here)) B, U.post n = L.reindex (Flat.eval A) ∧
      U.Above q (Line.const (raw.map f)) ∧ U.atEnd false = raw.map f ≫ x := by
  have h : raw.map f ≫ delta (d.app here) = delta (p.app here) :=
    (raw.map_comp _ _).symm.trans (congrArg raw.map hf)
  have k : (L.reindex (Flat.eval A)).post d = (Line.const (raw.map f)).post (delta (d.app here)) := by
    apply Line.ext
    intro X I z j
    exact (o (atLabel (Flat.eval A) z) j).trans
      (congrArg (fun w => atLabel w z) ((Flat.eval_over p).trans h.symm))
  obtain ⟨U, a, w⟩ := Line.pullback e _ _ k
  refine ⟨U, a, fun z j => congrArg (fun T => Line.val T z j) w, e.hom_ext ?_ ?_⟩
  · have z : U.atEnd false ≫ n = Flat.eval A ≫ L.atEnd false := congrArg (fun T => Line.atEnd T false) a
    erw [z, l, Category.assoc, y]
    exact (constantMode.adjunction.counit.naturality f).symm
  · erw [Category.assoc, hx, Category.comp_id]
    exact congrArg (fun T => Line.atEnd T false) w

theorem generic_leaf {z : δ (A.obj here) ⟶ B} (u : z ≫ n = Flat.eval A ≫ f) :
    introMap q z ≫ Flat.change e = Flat.box p ≫ mapped hf := by
  change introMap q z ≫ onMap e.w = _
  erw [onMap_intro, u, introMap, raw.map_comp, raw_eval_id, Category.id_comp]
  exact (onMap_box _).symm

variable (boxLine : (δ (A.obj here) ⟶ paths t a) → Line (δ (A.obj here)) (Flat.space q))

include y o l r M Q in
theorem homotopy_by
    (laws : ∀ (U : Line (δ (A.obj here)) B) (z : δ (A.obj here) ⟶ paths t a),
      U.Above q (Line.const (raw.map f)) → U.atEnd false = raw.map f ≫ x →
      z ≫ proj t a = raw.map (U.atEnd true) →
      (boxLine z).Above (Flat.display q) (Line.const (delta (f.app here))) ∧
      ∀ j, (boxLine z).atEnd j = introMap q (U.atEnd j)) :
    ∃ (H : Line (Flat.space p) (Flat.space d)) (U : Line (δ (A.obj here)) B)
      (z : δ (A.obj here) ⟶ paths t a),
      H.Above (Flat.display d) (Line.const (Flat.display p)) ∧
      H.atEnd false = mapped hf ∧ H.atEnd true = mapped hg ∧
      U.post n = L.reindex (Flat.eval A) ∧ U.Above q (Line.const (raw.map f)) ∧
      U.atEnd false = raw.map f ≫ x ∧ z ≫ proj t a = raw.map (U.atEnd true) ∧
      (Vertical.eval z).post m = U ∧ H.reindex (Flat.box p) =
        (boxLine z).post (Flat.change e) := by
  obtain ⟨U, v, w, a₀⟩ := lift_homotopy e y hf L o l M.point
  obtain ⟨z, i, j⟩ := M.argument (j := f.app here) U w a₀
  let Z := boxLine z
  obtain ⟨u, k⟩ := laws U z w a₀ i
  have endpoint (t) : U.atEnd t ≫ n = Flat.eval A ≫ L.atEnd t := congrArg (fun T => Line.atEnd T t) v
  have start : (Z.post (Flat.change e)).atEnd false = Flat.box p ≫ mapped hf :=
    (congrArg (· ≫ Flat.change e) (k false)).trans
      (generic_leaf e hf ((endpoint false).trans (congrArg (Flat.eval A ≫ ·) l)))
  have finish : (Z.post (Flat.change e)).atEnd true = Flat.box p ≫ mapped hg :=
    (congrArg (· ≫ Flat.change e) (k true)).trans
      (generic_leaf e hg ((endpoint true).trans (congrArg (Flat.eval A ≫ ·) r)))
  have over : (Z.post (Flat.change e)).Above (Flat.display d) (Line.const (Flat.box p ≫ Flat.display p)) := by
    erw [Flat.box, Flat.display, leaf_over]
    have h : raw.map f ≫ delta (d.app here) = raw.map p :=
      (raw.map_comp _ _).symm.trans (congrArg raw.map hf)
    intro X I z j
    exact (congrArg (fun m => atLabel m (Z.val z j)) (Flat.square e).w).trans
      ((congrArg (atLabel (delta (d.app here))) (u z j)).trans (congrArg (fun m => atLabel m z) h))
  obtain ⟨H, h, s, t, k⟩ := LocalLifting.line (LocalLifting.leaf _) (Flat.patch d) (Flat.filled Q.lawful)
    (mapped_over hf) (mapped_over hg) _ over start finish
  exact ⟨H, U, z, h, s, t, v, w, a₀, i, j, k⟩

include y o l r in
theorem fixed_homotopy :
    ∃ (H : Line (Flat.space p) (Flat.space d)) (U : Line (δ (A.obj here)) B)
      (z : δ (A.obj here) ⟶ paths t a),
      H.Above (Flat.display d) (Line.const (Flat.display p)) ∧
      H.atEnd false = mapped hf ∧ H.atEnd true = mapped hg ∧
      U.post n = L.reindex (Flat.eval A) ∧ U.Above q (Line.const (raw.map f)) ∧
      U.atEnd false = raw.map f ≫ x ∧ z ≫ proj t a = raw.map (U.atEnd true) ∧
      (Vertical.eval z).post m = U ∧ H.reindex (Flat.box p) =
        (M.boxed E (Q.pull e) (SmallFibers.pull s e) c R z).post (Flat.change e) := by
  exact homotopy_by e y M Q hf hg L o l r
    (M.boxed E (Q.pull e) (SmallFibers.pull s e) c R)
    (fun U _ w a₀ i => M.boxed_laws E (Q.pull e) (SmallFibers.pull s e) c R (j := f.app here) U w a₀ i)

end SquareKit.Cubical.SmoothModes.Crisp
