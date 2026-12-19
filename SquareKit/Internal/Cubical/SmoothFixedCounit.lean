import SquareKit.Internal.Cubical.SmoothPathExtension
import SquareKit.Internal.Cubical.SmoothComparisonNatural

/-! Apply the specified rule to the box-path computation mapped by
counit, then extend through the path box. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Flat.ReflexiveComparison
open CategoryTheory Limits IndexedTree Points StageFilling Presheaf Vertical Mixed Recenter Crisp
universe u
variable {K L J : Context.{u+1}} {A : Ordinary.{u+1}} {p : A ⟶ δ K}
    {a : Bool → (δ K ⟶ A)} {x : J ⟶ K} (U : ReflexiveComparison p a x)
    {π : J ⟶ L} {r : (paths p a).obj here ⟶ J} {z : J ⟶ (paths p a).obj here} (E : AtType π r z) (iz : U.path.app here = z)
    (ha : ∀ j, a j ≫ p = 𝟙 _) (Q : LocalOperations p) (s : SmallFibers.{u+1,u} p)
    (H : Line (δ J) (paths (display p) (introEnds p a)))
    (o : H.Above (target p a) (Line.const (delta x)))
    (l : H.atEnd false = introMap (proj p a) U.path ≫ U.decode)
    (n : H.atEnd true = U.refl)

abbrev counitEnds : Bool → (space (proj p a) ⟶ paths p a) :=
  Bool.rec (U.decode ≫ counitPath Q a) (exit (pathOps ha Q))

theorem counit_along : Along (proj p a) (source p a) (U.counitEnds ha Q) := by
  constructor
  intro j
  cases j
  · exact (Category.assoc _ _ _).trans ((congrArg (U.decode ≫ ·) (counitPath_over Q a)).trans U.laws.over)
  · exact exit_over _

include iz o l n in
theorem fixed_counit :
    Nonempty (AtType.Extended E (U.counit_along ha Q) (pathOps ha Q) (Vertical.small_fibers s)
      (H.post (counitPath Q a)) (Flat.box (proj p a))) := by
  cases iz
  have k : U.refl ≫ counitPath Q a = U.path := by
    apply paths_ext
    · exact (Category.assoc _ _ _).trans ((congrArg (U.refl ≫ ·) (counitPath_over Q a)).trans (U.projects.trans U.over.symm))
    · erw [counitPath, Flat.ap, pathMap_eval, U.value, U.constant]
      exact congrArg Line.const ((Category.assoc _ _ _).trans
        (congrArg (delta x ≫ ·) (Flat.beta Q.patch Q.lawful (a false))))
  apply AtType.extend_path E _ _ _ (LocalLifting.leaf _) _
  · intro Z I t j
    exact (congrArg (fun g => atLabel g (H.val t j)) (counitPath_over Q a)).trans
      ((o t j).trans (congrArg (fun g => atLabel g t) U.intro_over.symm))
  · intro j
    cases j
    · exact (congrArg (· ≫ counitPath Q a) l).trans (Category.assoc _ _ _)
    · exact (congrArg (· ≫ counitPath Q a) n).trans (k.trans
        (Flat.beta (pathOps ha Q).patch (pathOps ha Q).lawful U.path).symm)

end SquareKit.Cubical.SmoothModes.Flat.ReflexiveComparison
