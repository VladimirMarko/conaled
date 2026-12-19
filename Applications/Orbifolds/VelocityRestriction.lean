import Applications.Orbifolds.Velocity

/-! Pasting over the base torsor and transport to normalized vertical witnesses. -/
noncomputable section
namespace Orbifolds.Velocity
open CategoryTheory SquareKit SmoothOpenSite SheafTorsor
local notation "Sh" => Sheaf SmoothOpenSite.topology Type
variable (H : Type) [Group H] {X Y Z : Sh}

section
variable {A B C D E : Type*} [Category A] [Category B] [Category C] [Category D] [Category E]
variable (R : B ⥤ C) {P Q : A ⥤ B}

def Above {x y : B} (a : x ⟶ y) := ∃ h : R.obj x = R.obj y, R.map a = eqToHom h

theorem above_unique [R.Faithful] {x y : B} {u v : x ⟶ y} (hu : Above R u) (hv : Above R v) :
    u = v := by
  obtain ⟨_,a⟩ := hu
  obtain ⟨_,b⟩ := hv
  exact R.map_injective (a.trans b.symm)

theorem Above.comp {x y z : B} {u : x ⟶ y} {v : y ⟶ z} (hu : Above R u) (hv : Above R v) :
    Above R (u ≫ v) := by
  obtain ⟨h,a⟩ := hu
  obtain ⟨k,b⟩ := hv
  exact ⟨h.trans k,by rw [R.map_comp,a,b,eqToHom_trans]⟩

theorem Above.map {x y : B} {u : x ⟶ y} (hu : Above R u)
    (F : B ⥤ D) (S : D ⥤ E) (K : C ⥤ E) (e : F ⋙ S = R ⋙ K) : Above S (F.map u) := by
  obtain ⟨h,a⟩ := hu
  change Above (F ⋙ S) u
  rw [e]
  exact ⟨congrArg K.obj h,by rw [Functor.comp_map,a,eqToHom_map]⟩

theorem above_cancel [R.Full] [R.Faithful] (h : P ⋙ R = Q ⋙ R) (x : A) :
    Above R ((Functor.fullyFaithfulCancelRight R (eqToIso h)).hom.app x) := by
  refine ⟨Functor.congr_obj h x,?_⟩
  change R.map (R.preimage ((eqToIso h).hom.app x)) = _
  rw [Functor.map_preimage,eqToIso.hom,eqToHom_app]
end

local instance (X : Sh) : (out H X).IsEquivalence := by
  let _ := inner_equivalence H X
  exact second _ _

def rawComp (f : Y ⟶ X) (g : Z ⟶ Y) :
    pullRaw H f ⋙ pullRaw H g ≅ pullRaw H (g ≫ f) :=
  Functor.fullyFaithfulCancelRight (out H Z) (eqToIso (by
    rw [Functor.assoc,read_raw,← Functor.assoc,read_raw,Functor.assoc,restriction_comp,read_raw]))

theorem above_natural (f : Y ⟶ X) (x : Pairs H X) :
    Above (out H Y) ((natural H f).hom.app x) := by
  unfold natural
  exact above_cancel _ _ _

theorem paste (f : Y ⟶ X) (g : Z ⟶ Y) (x : Pairs H X) :
    (natural H g).hom.app ((pull H f).obj x) ≫
      (pullRaw H g).map ((natural H f).hom.app x) ≫
      (rawComp H f g).hom.app ((rawLift H X).obj x) = (composite H f g).hom.app x := by
  apply above_unique (out H Z)
  · apply Above.comp _ (above_natural H g _)
    apply Above.comp _ (Above.map _ (above_natural H f _) _ _ _ (read_raw H g))
    unfold rawComp
    exact above_cancel _ _ _
  · unfold composite
    exact above_cancel _ _ _

abbrev present (X : Sh) := VerticalStack.comparison (inner H X) (split H X)

def pullNormal (f : Y ⟶ X) : Target H X ⥤ Target H Y :=
  (present H X).functor ⋙ pullRaw H f ⋙ (present H Y).inverse

def normalized (f : Y ⟶ X) :
    pull H f ⋙ (classify H Y).functor ≅ (classify H X).functor ⋙ pullNormal H f :=
  Functor.isoWhiskerRight (natural H f) (present H Y).inverse ≪≫
    Functor.isoWhiskerLeft (rawLift H X)
      (Functor.isoWhiskerRight (present H X).counitIso.symm
        (pullRaw H f ⋙ (present H Y).inverse))
end Orbifolds.Velocity
