import Applications.Orbifolds.VerticalStack
import SquareKit.SmoothTorsorParameters

/-! The vertical lift for infinitesimally constant groupoids. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace Orbifolds.Velocity
open CategoryTheory Limits VerticalStack

variable {A B T : Type*} [Category A] [Category B] [Category T]
    (q : A ⥤ T) (e : B ⥤ T)

/-- Pullback of an equivalence along an arbitrary functor. -/
theorem second [q.IsEquivalence] : (CategoricalPullback.π₂ q e).IsEquivalence := by
  let F := CategoricalPullback.π₂ q e
  have ff : F.FullyFaithful := {
    preimage := fun {x y} f =>
      ⟨q.preimage (x.iso.hom ≫ e.map f ≫ y.iso.inv), f, by erw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩
    map_preimage := fun _ => rfl
    preimage_map := fun {x y} f => CategoricalPullback.hom_ext (by
      apply q.map_injective
      change q.map (q.preimage (x.iso.hom ≫ e.map f.snd ≫ y.iso.inv)) = _
      rw [Functor.map_preimage,← Category.assoc,← f.w,Category.assoc,Iso.hom_inv_id,Category.comp_id]) rfl }
  let := ff.full
  let := ff.faithful
  let : F.EssSurj := ⟨fun b => ⟨⟨_,b,q.objObjPreimageIso (e.obj b)⟩,⟨Iso.refl _⟩⟩⟩
  exact ({} : F.IsEquivalence)

open SquareKit SmoothOpenSite SheafTorsor SheafRelation SheafFunction
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
local notation "D" => SmoothOpenSite.infinitesimal
variable (H : Type) [Group H] (X : Sh)
local notation "G" => locallyConstantGroup H
abbrev line (X : Sh) := product D X
abbrev base : Torsor G (line X) ⥤ Torsor G X := restriction (parameterZero X)
abbrev constLine : Torsor G X ⥤ Torsor G (line X) := restriction (snd D X)

local instance : (base H X).IsEquivalence :=
  inferInstanceAs (parameterTorsorEquivalence (H := H) X).inverse.IsEquivalence
abbrev inner : Torsor G (line (line X)) ⥤ Torsor G (line X) :=
  restriction (parameterMap D (parameterZero X))

theorem inner_equivalence : (inner H X).IsEquivalence := by
  let : (inner H X ⋙ base H X).IsEquivalence := by
    change (base H (line X) ⋙ base H X).IsEquivalence
    infer_instance
  exact Functor.isEquivalence_of_comp_right _ (base H X)

def split : constLine H X ⋙ base H X ≅ 𝟭 _ := Iso.refl _
abbrev Pairs := CategoricalPullback (base H X) (base H X)
abbrev Target := Vertical (inner H X) (split H X)

def double := constLine H X ⋙ constLine H (line X)

def insert : Torsor G X ⥤ CategoricalPullback (inner H X) (constLine H X) where
  obj P := ⟨(double H X).obj P,P,Iso.refl _⟩
  map f := ⟨(double H X).map f,f,by
    exact (Category.comp_id ((constLine H X).map f)).trans (Category.id_comp _).symm⟩
  map_id P := CategoricalPullback.hom_ext ((double H X).map_id P) rfl
  map_comp f g := CategoricalPullback.hom_ext ((double H X).map_comp f g) rfl

theorem insert_equivalence : (insert H X).IsEquivalence := by
  let _ := inner_equivalence H X
  let _ := second (inner H X) (constLine H X)
  let _ : (insert H X ⋙ CategoricalPullback.π₂ _ _).IsEquivalence :=
    inferInstanceAs (𝟭 (Torsor G X)).IsEquivalence
  exact Functor.isEquivalence_of_comp_right _ (CategoricalPullback.π₂ _ _)

abbrev readBase := CategoricalPullback.π₂ (base H X) (base H X) ⋙ base H X

def classify : Pairs H X ≌ Target H X := by
  let _ := second (base H X) (base H X)
  let _ := insert_equivalence H X
  exact ((readBase H X).asEquivalence.trans (insert H X).asEquivalence).trans
    (comparison (inner H X) (split H X)).symm

variable {X} {Y Z : Sh}
abbrev changeLine (f : Y ⟶ X) : Torsor G (line X) ⥤ Torsor G (line Y) :=
  restriction (parameterMap D f)

def pull (f : Y ⟶ X) : Pairs H X ⥤ Pairs H Y where
  obj x := ⟨(changeLine H f).obj x.fst,(changeLine H f).obj x.snd,
    (restriction f).mapIso x.iso⟩
  map a := ⟨(changeLine H f).map a.fst,(changeLine H f).map a.snd,by
    exact ((restriction f).map_comp _ _).symm.trans
      ((congrArg (restriction f).map a.w).trans ((restriction f).map_comp _ _))⟩
  map_id x := CategoricalPullback.hom_ext ((changeLine H f).map_id _) ((changeLine H f).map_id _)
  map_comp a b := CategoricalPullback.hom_ext ((changeLine H f).map_comp _ _)
    ((changeLine H f).map_comp _ _)

abbrev Raw (X : Sh) := CategoricalPullback (inner H X) (constLine H X)

def pullRaw (f : Y ⟶ X) : Raw H X ⥤ Raw H Y where
  obj x := ⟨(changeLine H (parameterMap D f)).obj x.fst,(restriction f).obj x.snd,
    (changeLine H f).mapIso x.iso⟩
  map a := ⟨(changeLine H (parameterMap D f)).map a.fst,(restriction f).map a.snd,by
    exact ((changeLine H f).map_comp _ _).symm.trans
      ((congrArg (changeLine H f).map a.w).trans ((changeLine H f).map_comp _ _))⟩
  map_id x := CategoricalPullback.hom_ext ((changeLine H _).map_id _) ((restriction f).map_id _)
  map_comp a b := CategoricalPullback.hom_ext ((changeLine H _).map_comp _ _)
    ((restriction f).map_comp _ _)

abbrev rawLift (X : Sh) := readBase H X ⋙ insert H X

abbrev out (X : Sh) := CategoricalPullback.π₂ (inner H X) (constLine H X)

local instance (X : Sh) : (out H X).IsEquivalence := by
  let _ := inner_equivalence H X
  exact second _ _

theorem read_insert (X : Sh) : rawLift H X ⋙ out H X = readBase H X := by
  have h : insert H X ⋙ out H X = 𝟭 _ := rfl
  unfold rawLift
  rw [Functor.assoc,h,Functor.comp_id]

theorem read_pull (f : Y ⟶ X) : pull H f ⋙ readBase H Y = readBase H X ⋙ restriction f := by
  have h : pull H f ⋙ CategoricalPullback.π₂ _ _ =
      CategoricalPullback.π₂ _ _ ⋙ changeLine H f := rfl
  have k : changeLine H f ⋙ base H Y = base H X ⋙ restriction f :=
    parameterTorsorEquivalence_inverse_base_change f
  unfold readBase
  rw [← Functor.assoc,h,Functor.assoc,k,Functor.assoc]

theorem read_raw (f : Y ⟶ X) : pullRaw H f ⋙ out H Y = out H X ⋙ restriction f := rfl

def natural (f : Y ⟶ X) :
    pull H f ⋙ rawLift H Y ≅ rawLift H X ⋙ pullRaw H f :=
  Functor.fullyFaithfulCancelRight (out H Y) (eqToIso (by
    rw [Functor.assoc,read_insert,read_pull,Functor.assoc (rawLift H X),read_raw,← Functor.assoc (rawLift H X),read_insert]))

def composite (f : Y ⟶ X) (g : Z ⟶ Y) :
    pull H f ⋙ pull H g ⋙ rawLift H Z ≅
      rawLift H X ⋙ pullRaw H (g ≫ f) :=
  Functor.fullyFaithfulCancelRight (out H Z) (eqToIso (by
    rw [Functor.assoc,Functor.assoc,read_insert,read_pull,← Functor.assoc,read_pull,
      Functor.assoc,restriction_comp,Functor.assoc (rawLift H X),read_raw,← Functor.assoc (rawLift H X),read_insert]))

end Orbifolds.Velocity
