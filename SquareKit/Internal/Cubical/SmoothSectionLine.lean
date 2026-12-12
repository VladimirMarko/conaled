import SquareKit.Internal.Cubical.SmoothSectionSpace
import SquareKit.Internal.Cubical.SmoothVerticalPatch

/-! Change the parameter of a section space along an interval.
The cylinder commutes with the domain pullback by an explicit isomorphism. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace SquareKit.Cubical.SmoothModes
open CategoryTheory Limits IndexedTree Box PathStart
universe u
variable {A W P Q : Ordinary.{u}}

def cylinderMap (f : P ⟶ Q) : cylinder P ⟶ cylinder Q := sideChange (Extent.top Q) f

theorem cylinderMap_comp (f : P ⟶ Q) (g : Q ⟶ W) :
    cylinderMap (f ≫ g) = cylinderMap f ≫ cylinderMap g := rfl

theorem cylinder_square (f : P ⟶ Q) :
    IsPullback (sideChange (Extent.top Q) f) (parameter (Extent.top P))
      (parameter (Extent.top Q)) f := by
  apply IsPullback.of_forall_isPullback_app
  intro X
  apply IsPullback.of_forall_isPullback_app
  intro I
  rw [Types.isPullback_iff]
  refine ⟨rfl, ?_, ?_⟩
  · intro a b h
    exact Side.ext h.2 (congrArg (Side.r (φ := Extent.top Q) (X := X) (I := I)) h.1)
  · intro b w h
    exact ⟨⟨w,rfl,b.r⟩, Side.ext h.symm rfl, rfl⟩

namespace SectionSpace
def cylinderOver (S : Over W) : Over W :=
  Over.mk (parameter (Extent.top S.left) ≫ S.hom)

def endpoint (S : Over W) (b : Bool) : S ⟶ cylinderOver S :=
  Over.homMk (Vertical.insert S.left b) rfl

def forget (S : Over W) : cylinderOver S ⟶ S :=
  Over.homMk (parameter (Extent.top S.left)) rfl

variable (S : Over W) (f : A ⟶ W)
def cylinderIso : cylinder (pullback S.hom f) ≅ pullback (cylinderOver S).hom f :=
  ((cylinder_square (pullback.fst S.hom f)).paste_vert (IsPullback.of_hasPullback S.hom f)).isoIsPullback
    _ _ (IsPullback.of_hasPullback _ _)

@[reassoc (attr := simp)] theorem cylinderIso_fst :
    (cylinderIso S f).hom ≫ pullback.fst _ _ =
      sideChange (Extent.top S.left) (pullback.fst S.hom f) :=
  IsPullback.isoIsPullback_hom_fst _ _ _ _

@[reassoc (attr := simp)] theorem cylinderIso_snd :
    (cylinderIso S f).hom ≫ pullback.snd _ _ =
      parameter (Extent.top _) ≫ pullback.snd S.hom f :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

variable {B M : Ordinary.{u}} (i : A ⟶ B) (q : M ⟶ B)
def readTrace : (cylinderOver S ⟶ space f i q) ≃
    {y : cylinder (pullback S.hom f) ⟶ M //
      y ≫ q = parameter (Extent.top _) ≫ pullback.snd S.hom f ≫ i} :=
  (read _ _ _ _).trans {
    toFun := fun x => ⟨(cylinderIso S f).hom ≫ x.val, by
      rw [Category.assoc, x.property, cylinderIso_snd_assoc]⟩
    invFun := fun y => ⟨(cylinderIso S f).inv ≫ y.val, by
      rw [Category.assoc, Iso.inv_comp_eq, y.property, cylinderIso_snd_assoc]⟩
    left_inv := fun x => Subtype.ext (Iso.inv_hom_id_assoc _ _)
    right_inv := fun y => Subtype.ext (Iso.hom_inv_id_assoc _ _) }

variable {S f i q}
theorem read_endpoint (x : cylinderOver S ⟶ space f i q) (b : Bool) :
    (read _ _ _ _ (endpoint S b ≫ x)).val =
      Vertical.insert _ b ≫ (readTrace _ _ _ _ x).val := by
  refine (read_along x (endpoint S b)
    (Vertical.insert _ b ≫ (cylinderIso S f).hom) ?_ ?_).trans (Category.assoc _ _ _)
  · rw [Category.assoc, cylinderIso_fst]
    rfl
  · rw [Category.assoc, cylinderIso_snd]
    rfl

theorem read_forget (x : S ⟶ space f i q) :
    (readTrace _ _ _ _ (forget S ≫ x)).val = parameter (Extent.top _) ≫ (read _ _ _ _ x).val := by
  change (cylinderIso S f).hom ≫ (read _ _ _ _ (forget S ≫ x)).val = _
  rw [read_pre, ← Category.assoc]
  have h : (cylinderIso S f).hom ≫ ((Over.pullback f).map (forget S)).left =
      parameter (Extent.top (pullback S.hom f)) := by
    apply pullback.hom_ext
    · simp [Over.pullback]
      rfl
    · simp [Over.pullback]
  rw [h]
end SectionSpace
end SquareKit.Cubical.SmoothModes
