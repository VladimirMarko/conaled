import Applications.Geometry.Nisnevich.Support
import SquareKit.Internal.ContinuousAdjunction
import SquareKit.SheafPredicateTransport

/-! Smooth finitely presented maps give inverse images on ordinary Nisnevich
sheaves by viewing each smooth test over T as a smooth test over S. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite SquareKit.Internal
namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
universe u w
variable {S T R : Scheme.{u}} (b : T ⟶ S) [Smooth b] [QuasiCompact b] [QuasiSeparated b]

abbrev postcompose : SmoothSite T ⥤ SmoothSite S :=
  MorphismProperty.Over.map ⊤ (show smoothFP b from ⟨inferInstance, inferInstance, inferInstance⟩)

def siteAdjunction : postcompose b ⊣ baseChange b :=
  MorphismProperty.Over.mapPullbackAdj smoothFP ⊤ b
    ⟨inferInstance, inferInstance, inferInstance⟩ trivial

variable [CompactSpace T] [QuasiSeparatedSpace T]

/-- Postcomposition changes neither the underlying schemes nor the square. -/
instance postcompose_isContinuous : (postcompose b).IsContinuous (topology T) (topology S) where
  op_comp_isSheaf_of_types P := by
    apply (isSheaf_iff_isSheaf_of_type _ _).mp
    apply (isSheaf_iff_excision _).mpr
    constructor
    · intro X hX
      have : IsEmpty ((postcompose b).obj X).left := hX
      exact ⟨Types.isTerminalEquivUnique _
        (P.isTerminalOfBotCover _ (squareTopology_le _ (empty_mem_squareTopology _)))⟩
    · intro sq hd
      have : AlgebraicGeometry.Nisnevich.IsDistinguished
          ((sq.map (postcompose b)).map (forget S)) := hd
      exact types_excision (sq.map (postcompose b)) P.obj P.property

abbrev inverseImage (A : Type*) [Category A] :
    Sheaf (topology S) A ⥤ Sheaf (topology T) A :=
  (postcompose b).sheafPushforwardContinuous A _ _

def inverseImageId (A : Type*) [Category A] :
    inverseImage (𝟙 T) A ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (MorphismProperty.Over.mapId (P := smoothFP) ⊤ T) _ _

def inverseImageComp [CompactSpace R] [QuasiSeparatedSpace R]
    (c : R ⟶ T) [Smooth c] [QuasiCompact c] [QuasiSeparated c] (A : Type*) [Category A] :
    inverseImage b A ⋙ inverseImage c A ≅ inverseImage (c ≫ b) A :=
  Functor.sheafPushforwardContinuousComp'
    (MorphismProperty.Over.mapComp ⊤
      (show smoothFP c from ⟨inferInstance, inferInstance, inferInstance⟩)
      (show smoothFP b from ⟨inferInstance, inferInstance, inferInstance⟩)).symm _ _ _ _

variable [CompactSpace S] [QuasiSeparatedSpace S]

def geometric : GeometricMorphism (Sheaf (topology T) (Type w)) (Sheaf (topology S) (Type w)) :=
  .ofContinuousAdjunction _ _ (siteAdjunction b)

theorem directImage_eq : (geometric b).directImage = restrictSheaf (Type w) b := rfl

def kanComparison :
    (sheafToPresheaf (topology S) (Type (u + 1)) ⋙ (baseChange b).op.lan ⋙
      presheafToSheaf (topology T) (Type (u + 1))) ≅ inverseImage b (Type (u + 1)) :=
  (restrictAdjunction b).leftAdjointUniq (geometric b).adjunction

open SquareKit SheafPredicate

variable {X Y : Sheaf (topology S) (Type w)}

/-- For postcomposition the transported predicate can be read on the same section. -/
theorem transport_iff (P : Subfunctor X.obj) (hP : Closed P) (U : SmoothSite T)
    (x : X.obj.obj (op ((postcompose b).obj U))) :
    (transport (geometric b).inverseImage P hP).obj (op U) x ↔
      P.obj (op ((postcompose b).obj U)) x := by
  constructor
  · rintro ⟨a, rfl⟩
    exact a.property
  · exact fun h => ⟨⟨x, h⟩, rfl⟩

theorem localImage_iff (P : Subfunctor X.obj) (hP : Closed P) (f : X ⟶ Y)
    (U : SmoothSite T) (y : Y.obj.obj (op ((postcompose b).obj U))) :
    (SheafImage.localImage (transport (geometric b).inverseImage P hP)
      ((geometric b).inverseImage.map f)).obj (op U) y ↔
    (SheafImage.localImage P f).obj (op ((postcompose b).obj U)) y := by
  rw [← transport_localImage _ (geometric b).adjunction]
  exact transport_iff b _ (SheafImage.localImage_isSheaf P f) U y


/-- A proposition on any sheaf. It asks if the test lies over the specified open. -/
def overOpen (A : Sheaf (topology S) (Type w)) (V : S.Opens) : Subfunctor A.obj where
  obj U _ := ∀ x, U.unop.hom x ∈ V
  map := by
    intro U W f a ha x
    rw [← MorphismProperty.Over.w f.unop]
    exact ha (f.unop.left x)

omit [CompactSpace S] [QuasiSeparatedSpace S] in
lemma overOpen_closed (A : Sheaf (topology S) (Type w)) (V : S.Opens) :
    Closed (overOpen A V) := by
  apply (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type _ _).mp A.property)).mpr
  intro U a ha x
  obtain ⟨W, f, hf, y, rfl⟩ := point_lift ha x
  have h : W.hom y ∈ V := hf y
  rw [← MorphismProperty.Over.w f] at h
  exact h

lemma transport_overOpen (A : Sheaf (topology S) (Type w)) (V : S.Opens) :
    transport (geometric b).inverseImage _ (overOpen_closed A V) =
      overOpen ((geometric b).inverseImage.obj A) (b ⁻¹ᵁ V) := by
  ext U x
  exact transport_iff b _ (overOpen_closed A V) U.unop x

end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
