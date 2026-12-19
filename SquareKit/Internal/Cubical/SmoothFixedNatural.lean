import SquareKit.Internal.Cubical.SmoothPathExtension
import SquareKit.Internal.Cubical.SmoothComparisonNatural
import SquareKit.Internal.Cubical.SmoothPathComposite

/-! Naturality by crisp induction at the composite of the mapped source
computation with the reversed target computation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.ReflexiveComparison
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Recenter Crisp
universe u
variable {K L J : Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    {a : Bool → (δ K ⟶ A)} {x : J ⟶ K} (U : ReflexiveComparison p a x)
    {π : J ⟶ L} {r : (paths p a).obj here ⟶ J} {z : J ⟶ (paths p a).obj here} (E : AtType π r z) (iz : U.path.app here = z)
    (H : Line (δ J) (paths (display p) (introEnds p a)))
    (o : H.Above (target p a) (Line.const (delta x)))
    (l : H.atEnd false = introMap (proj p a) U.path ≫ U.decode)
    (n : H.atEnd true = U.refl)

variable {J' D : Context.{u+1}} {B : Ordinary.{u+1}} {q : B ⟶ δ D}
    {b : Bool → (δ D ⟶ B)} {y : J' ⟶ D} {σ : J ⟶ J'} {f : K ⟶ D} {m : A ⟶ B}
    (h : m ≫ q = p ≫ delta f) (k : ∀ j, a j ≫ m = delta f ≫ b j)
    (V : ReflexiveComparison q b y) (e : x ≫ f = σ ≫ y)
    (hb : ∀ j, b j ≫ q = 𝟙 _) (T : LocalOperations q) (sq : SmallFibers.{u+1,u} q)
    (G : Line (δ J') (paths (display q) (introEnds q b)))
    (v : G.Above (target q b) (Line.const (delta y)))
    (d : G.atEnd false = introMap (proj q b) V.path ≫ V.decode)
    (g : G.atEnd true = V.refl)

abbrev naturalEnds : Bool → (space (proj p a) ⟶ paths (display q) (introEnds q b)) :=
  Bool.rec (U.decode ≫ mapBoxPath h k) (mapPathBox h k ≫ V.decode)

theorem natural_along :
    Along (target q b) (source p a ≫ delta f) (U.naturalEnds h k V) := by
  have t : mapBoxPath h k ≫ target q b = target p a ≫ delta f := pathMap_over _ _
  constructor
  intro j
  cases j
  · exact (Category.assoc _ _ _).trans ((congrArg (U.decode ≫ ·) t).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ delta f) U.laws.over)))
  · exact (Category.assoc _ _ _).trans ((congrArg (mapPathBox h k ≫ ·) V.laws.over).trans (onMap_over _))

include e k in
theorem maps_refl_pre {u : δ J ⟶ paths p a} {w : δ J' ⟶ paths q b}
    (a₀ : u ≫ proj p a = delta x) (a₁ : w ≫ proj q b = delta y)
    (b₀ : Vertical.eval u = Line.const (delta x ≫ a false))
    (b₁ : Vertical.eval w = Line.const (delta y ≫ b false)) :
    u ≫ pathMap h k = delta σ ≫ w := by
  refine maps_refl h k e a₀ ?_ b₀ ?_
  · rw [Category.assoc, a₁]
    rfl
  · rw [eval_reindex, b₁]
    exact congrArg Line.const (Category.assoc (delta σ) (delta y) (b false)).symm

include iz e o l n v d g in
theorem fixed_natural :
    ∃ C : PathComposite (target q b) (delta (σ ≫ y)) (H.post (mapBoxPath h k)) (G.reindex (delta σ)).reverse,
      Nonempty (AtType.Extended E (U.natural_along h k V) (targetOps hb T.lawful)
        (Vertical.small_fibers (small sq)) C.path (Flat.box (proj p a))) := by
  have t : mapBoxPath h k ≫ target q b = target p a ≫ delta f := pathMap_over _ _
  cases iz
  have i : introMap (proj p a) U.path ≫ mapPathBox h k = delta σ ≫ introMap (proj q b) V.path := by
    rw [mapPathBox, onMap_intro, maps_refl_pre h k e U.over V.over U.constant V.constant]
    erw [introMap, introMap, raw.map_comp, Category.assoc]
  have j : U.refl ≫ mapBoxPath h k = delta σ ≫ V.refl :=
    maps_refl_pre (onMap_over h) (mapped_ends h k) e U.projects V.projects U.value V.value
  have c : delta x ≫ delta f = delta (σ ≫ y) := congrArg delta e
  have a₀ : (H.post (mapBoxPath h k)).Above (target q b) (Line.const (delta (σ ≫ y))) := by
    intro Z I r z
    exact (congrArg (fun w => atLabel w (H.val r z)) t).trans
      ((congrArg (atLabel (delta f)) (o r z)).trans (congrArg (fun w => atLabel w r) c))
  obtain ⟨C⟩ := compose_lines (targetOps hb T.lawful).lawful a₀
    (show (G.reindex (delta σ)).reverse.Above (target q b) (Line.const (delta (σ ≫ y))) from fun z r => v (atLabel (delta σ) z) (Chain.reverse r))
    ((congrArg (· ≫ mapBoxPath h k) n).trans (j.trans ((congrArg (delta σ ≫ ·) g.symm).trans (Line.reverse_atEnd (G.reindex (delta σ)) false).symm)))
  refine ⟨C, AtType.extend_path E _ _ _ (LocalLifting.leaf _) _ ?_ ?_⟩
  · have u : introMap (proj p a) U.path ≫ source p a ≫ delta f = delta (σ ≫ y) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ delta f) U.intro_over).trans c)
    intro Z I r z
    exact (C.above r z).trans (congrArg (fun w => atLabel w r) u.symm)
  · intro z
    cases z
    · exact C.start.trans ((congrArg (· ≫ mapBoxPath h k) l).trans (Category.assoc _ _ _))
    · exact C.finish.trans ((Line.reverse_atEnd (G.reindex (delta σ)) true).trans
        ((congrArg (delta σ ≫ ·) d).trans ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ V.decode) i.symm).trans (Category.assoc _ _ _)))))
end SquareKit.Cubical.SmoothModes.Flat.ReflexiveComparison
