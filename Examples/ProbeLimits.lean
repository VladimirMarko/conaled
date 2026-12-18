import Applications.Orbifolds.ThickBundles
import Examples.ProlongTensor
import Examples.VerticalFamilies

/-! Vertical cones on charts and local charts without a global section. -/
noncomputable section
namespace Examples.ProbeLimits
open CategoryTheory Limits SquareKit SmoothOpenSite SmoothPresentationSite
open Orbifolds ProbeLimits ProbeTangent EuclideanOpen

def openVertical (U : Domain) (n : ℕ) :
    (iterate n).obj (pairObject (code U)) ≅
      (iterate n).obj (verticalObject (embedding.obj U)) :=
  (iterate n).mapIso (verticalIso (code U))

def threeVelocities (U : Domain) : Ambient :=
  ⟨limit (axes (embedding.obj U) 3),fiber_power (presented (code U)) 3⟩

def nested (U : Domain) : Ambient :=
  ⟨verticalObject (dualSheaf (threeVelocities U).obj),
    vertical_closed (tangent (threeVelocities U).property)⟩

example (F : Ambient) (n : ℕ) :
    PreservesLimit (axes F.obj 3) (iterate n) := by infer_instance

open SheafGroupoid Bundle SheafRelation
open Orbifolds.ThickBundles Orbifolds.ProlongTensor
local notation "D" => PresentationGeometry.infinitesimal SmoothOpenSite.topology

abbrev forgetBoth (X : Sheaf SmoothOpenSite.topology Type) : thick X ⟶ X := snd D _ ≫ snd D X

abbrev hard := Bundle.reindex Examples.ProlongTensor.reverse.right
  (forgetBoth Examples.ProlongTensor.base)

theorem locally_regular :
    Nonempty (regular _ (object hard) ≅ Bundle.reindex hard (expand (coverMap hard))) :=
  ⟨trivialization hard⟩

theorem no_section (s : Examples.ProlongTensor.base ⟶ charts hard)
    (e : s ≫ coverMap hard = 𝟙 _) : False := by
  let z : Examples.ProlongTensor.base ⟶ thick Examples.ProlongTensor.base := parameterZero Examples.ProlongTensor.base ≫ parameterZero _
  let l := expand s ≫ evaluate (representative hard)
  have h : l ≫ projection hard = 𝟙 _ := by
    unfold l
    rw [Category.assoc,over]
    change expand (s ≫ coverMap hard) = _
    rw [e]
    rfl
  let k := z ≫ l ≫ reindexTotalMap Examples.ProlongTensor.reverse.right
    (forgetBoth Examples.ProlongTensor.base)
  have hk : k ≫ Bundle.projection Examples.ProlongTensor.reverse.right = 𝟙 _ := by
    unfold k
    change z ≫ (l ≫ Bundle.projection hard) ≫ forgetBoth Examples.ProlongTensor.base = _
    rw [h,Category.id_comp]
    rfl
  apply Examples.ProlongTensor.no_reverse (k ≫ BalancedProduct.anchor Examples.ProlongTensor.reverse.right)
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun a => k ≫ a) Examples.ProlongTensor.same_base).trans hk)

def liftedLimit (F : Ambient) (n : ℕ) :
    IsLimit ((power n).mapCone (limit.cone (pair F (tangentFunctor.obj F)))) :=
  isLimitOfPreserves (power n) (limit.isLimit _)

open Orbifolds.AtlasProbe SheafFunction Orbifolds.VerticalFamilies
theorem lifted_vertical (F : Ambient) (n : ℕ) :
    IsPullback ((iterate n).map (verticalIn F.obj)) ((iterate n).map (verticalBase F.obj))
      ((iterate n).map (prolongMap (dualSheafZero F.obj))) ((iterate n).map (constant F.obj)) :=
  (vertical_pullback F.obj).map (iterate n)

theorem hard_maps (a b : hard ⟶ hard)
    (h : label (canonical hard) (canonical hard) a = label (canonical hard) (canonical hard) b) :
    a = b := label_faithful _ _ _ _ h

open scoped CategoryTheory.Pseudofunctor.StrongTrans
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "J" => SheafCover.topology (J := SmoothOpenSite.topology)

def recoverModification (G : Operations SmoothOpenSite.topology) [G.Laws]
    (S : Pseudofunctor (LocallyDiscrete Shᵒᵖ) Cat.{0,1}) [S.IsStack J]
    (a b : bundles G ⟶ S) :
    (a ⟶ b) ≃ ((universal G S).functor.obj a ⟶ (universal G S).functor.obj b) :=
  (universal G S).fullyFaithfulFunctor.homEquiv

end Examples.ProbeLimits
