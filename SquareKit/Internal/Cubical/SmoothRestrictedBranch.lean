import SquareKit.Internal.Cubical.SmoothBoxPath
import SquareKit.Internal.Cubical.SmoothComparisonNatural

/-! Pull the chosen computation line through the square comparing
ordinary paths to paths at the second box. Retain both coordinates. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Marked
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Flat Recenter
universe u
variable {K L : Context.{u+1}} {A B : Ordinary.{u+1}} {p : A ⟶ δ K}
    {q : B ⟶ δ (A.obj here)} {x : δ K ⟶ A} {m : B ⟶ A} {a : Bool → (δ (A.obj here) ⟶ B)}
    (M : Marked p x q m a) {π : K ⟶ L} (E : AtType π (projection p q a) M.reflIndex)
    (P : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (c : Extension (Flat.box p) (source q a))
    {b : δ K ⟶ M.boxPaths.total} (R : M.Branch E P s c b)
    (D : Decoded M.point c) (i : D.reflPath = M.reflPath)
    (j : D.reflBox = b) (w : Flat.inner c ≫ D.decode = R.value)

structure Restricted where
  U : ReflexiveComparison q a (x.app here)
  n : paths (Flat.display q) (introEnds q a) ⟶ M.boxPaths.total
  H : Line (δ K) (paths (Flat.display q) (introEnds q a))
  path : U.path = M.reflPath
  laws : D.laws.Restricts U.laws c.unit n
  square : IsPullback n (Flat.target q a) M.boxPaths.display (Flat.box p)
  action : M.boxPaths.line n = (Vertical.eval (𝟙 _)).post (Flat.change M.square)
  compute : H.post n = R.beta
  above : H.Above (Flat.target q a) (Line.const (raw.map x))
  start : H.atEnd false = introMap (proj q a) U.path ≫ U.decode
  finish : H.atEnd true = U.refl

include i j w in
theorem restricted : Nonempty (M.Restricted E P s c R D) := by
  obtain ⟨n, g, V, t, u, o⟩ := D.restrict M.square M.over M.left M.right
  obtain ⟨z, e, k, v⟩ := D.refl_at M.square M.over t u
  have r : R.beta.Above M.boxPaths.display (Line.const (raw.map x ≫ Flat.box p)) := by
    have y : delta M.reflIndex ≫ Flat.inner c ≫ c.display = raw.map x ≫ Flat.box p :=
      (Category.assoc _ _ _).symm.trans (boxed_point c.unit_square M.refl_over)
    intro Z I a b
    exact (R.vertical a b).trans (congrArg (fun g => atLabel g a) y)
  obtain ⟨H, h, d⟩ := Line.pullback t R.beta (Line.const (raw.map x)) (Line.ext r)
  have l (a) : H.atEnd a ≫ n = R.beta.atEnd a := congrArg (fun T => Line.atEnd T a) h
  have p₀ (idx) : H.atEnd idx ≫ Flat.target q a = raw.map x := congrArg (fun T => Line.atEnd T idx) d
  have y : H.atEnd true = z := t.hom_ext ((l true).trans (R.finish.trans (v.trans j).symm))
    ((p₀ true).trans e.symm)
  have f : H.atEnd false = introMap (proj q a) M.reflPath ≫ g := by
    apply t.hom_ext
    · exact (l false).trans (R.start.trans ((congrArg (delta M.reflIndex ≫ ·) w.symm).trans
        ((congrArg (introMap (proj q a) M.reflPath ≫ ·) o.forward.symm).trans (Category.assoc _ _ _).symm)))
    · erw [p₀, Category.assoc, V.over, introMap, source, Flat.display, Flat.box, Category.assoc,
        leaf_over, ← raw.map_comp, M.refl_over]
      rfl
  have a₀ : H.Above (Flat.target q a) (Line.const (raw.map x)) := fun z k => congrArg (fun T => Line.val T z k) d
  have I : BasedInduction (raw.map D.reflPath) := D.induction
  rw [i] at I
  exact ⟨⟨⟨M.reflPath, M.refl_over, M.refl_line, I, g, V, z, e, k, ⟨H, a₀, f, y⟩⟩, n,
    H, rfl, o, t, u, h, a₀, f, y⟩⟩

end SquareKit.Cubical.SmoothModes.Crisp.Marked
