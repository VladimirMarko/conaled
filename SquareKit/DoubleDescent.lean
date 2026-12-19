import Mathlib.CategoryTheory.Sites.LocallySurjective
import SquareKit.SmoothDualSheaf
import Mathlib.CategoryTheory.Limits.Fubini

/-! Compare the two augmentations of a double diagram on the original legs. -/
noncomputable section
namespace SquareKit.DoubleDescent
open CategoryTheory Limits

variable {J K C : Type*} [Category* J] [Category* K] [Category* C]
variable {F : J ⥤ K ⥤ C}

structure Resolution (F : J ⥤ K ⥤ C) where
  rows : DiagramOfCocones F
  exactRows : ∀ j, IsColimit (rows.obj j)
  outer : Cocone rows.coconePoints
  exactOuter : IsColimit outer

namespace Resolution
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (R : Resolution F)

def leg (j : J) (k : K) : (F.obj j).obj k ⟶ R.outer.pt :=
  (R.rows.obj j).ι.app k ≫ R.outer.ι.app j

@[reassoc]
theorem first {i j : J} (f : i ⟶ j) (k : K) :
    (F.map f).app k ≫ R.leg j k = R.leg i k := by
  have h : (R.rows.obj i).ι.app k ≫ R.rows.coconePoints.map f =
      (F.map f).app k ≫ (R.rows.obj j).ι.app k := (R.rows.map f).w k
  rw [leg,← Category.assoc,← h,Category.assoc,R.outer.w,leg]

@[reassoc]
theorem second (j : J) {k l : K} (f : k ⟶ l) :
    (F.obj j).map f ≫ R.leg j l = R.leg j k := by
  rw [leg,← Category.assoc,(R.rows.obj j).w,leg]

theorem detect {X : C} {f g : R.outer.pt ⟶ X}
    (h : ∀ j k, R.leg j k ≫ f = R.leg j k ≫ g) : f = g := by
  apply R.exactOuter.hom_ext
  intro j
  apply (R.exactRows j).hom_ext
  intro k
  simpa only [leg,Category.assoc] using h j k

variable (S : Resolution F.flip)

abbrev column (j : J) : Cocone (F.obj j) where
  pt := S.outer.pt
  ι := {
    app k := S.leg k j
    naturality _ _ f := (S.first f j).trans (Category.comp_id _).symm }

def across : Cocone R.rows.coconePoints where
  pt := S.outer.pt
  ι := {
    app j := (R.exactRows j).desc (column S j)
    naturality i j f := by
      erw [Functor.const_obj_map,Category.comp_id]
      apply (R.exactRows i).hom_ext
      intro k
      have h : (R.rows.obj i).ι.app k ≫ R.rows.coconePoints.map f =
          (F.map f).app k ≫ (R.rows.obj j).ι.app k := (R.rows.map f).w k
      erw [← Category.assoc,h,Category.assoc,(R.exactRows j).fac,(R.exactRows i).fac]
      exact S.second k f }

def compare := R.exactOuter.desc (R.across S)

@[reassoc]
theorem compare_leg (j : J) (k : K) : R.leg j k ≫ R.compare S = S.leg k j := by
  rw [leg,compare,Category.assoc,R.exactOuter.fac]
  exact (R.exactRows j).fac (column S j) k

def exchange : R.outer.pt ≅ S.outer.pt where
  hom := R.compare S
  inv := S.compare R
  hom_inv_id := R.detect fun j k => by rw [compare_leg_assoc,compare_leg,Category.comp_id]
  inv_hom_id := S.detect fun k j => by rw [compare_leg_assoc,compare_leg,Category.comp_id]

/-- Maps between allowed presentations are compared on every double leg.
No chosen inverse or comparison of the quotient objects occurs in the inputs. -/
theorem natural {F' : J ⥤ K ⥤ C} (R' : Resolution F') (S' : Resolution F'.flip)
    (u : F ⟶ F') (f : R.outer.pt ⟶ R'.outer.pt) (g : S.outer.pt ⟶ S'.outer.pt)
    (hf : ∀ j k, R.leg j k ≫ f = (u.app j).app k ≫ R'.leg j k)
    (hg : ∀ j k, S.leg k j ≫ g = (u.app j).app k ≫ S'.leg k j) :
    f ≫ (R'.exchange S').hom = (R.exchange S).hom ≫ g := by
  apply R.detect
  intro j k
  change _ ≫ f ≫ R'.compare S' = _ ≫ R.compare S ≫ g
  rw [← Category.assoc,hf,Category.assoc,compare_leg,compare_leg_assoc,hg]

end Resolution
end SquareKit.DoubleDescent

namespace SquareKit.SmoothOpenSite
open CategoryTheory Opposite SmoothPresentationSite SmoothGeometricKL

/-- Local lifts over a dual stage may be chosen on dualized parameter covers. -/
theorem dual_local {F G : Siteᵒᵖ ⥤ Type} (u : F ⟶ G)
    [Presheaf.IsLocallySurjective topology u] :
    Presheaf.IsLocallySurjective topology (Functor.whiskerLeft dualStages u) := by
  constructor
  intro A x
  exact dualParameterSieve_cover (Presheaf.imageSieve u x)
    (Presheaf.imageSieve_mem topology u x) A.unop (𝟙 (op (dual A.unop)))

end SquareKit.SmoothOpenSite
