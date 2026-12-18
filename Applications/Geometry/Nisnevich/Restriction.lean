import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.Types
import Applications.Geometry.Nisnevich.SmoothSquareTopology
import SquareKit.SheafExcisionConverse

/-! Ordinary excision detects Nisnevich sheaves on smooth finite-presentation sites.
Restriction along geometric base change transports this test. -/
set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u w

namespace AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
open AlgebraicGeometry.Nisnevich
variable {S T R : Scheme.{u}}

/-- The selective pullback of each leg and their intersection all stay on the site. -/
lemma matching_of_excision (P : (SmoothSite S)ᵒᵖ ⥤ Type w)
    (h : ∀ sq : Square (SmoothSite S), IsDistinguished (sq.map (forget S)) →
      (sq.op.map P).IsPullback)
    {X Y U V : SmoothSite S} (f : Y ⟶ X) (i : U ⟶ X) (p : V ⟶ X)
    (hd : IsDistinguished (squareOfArrows i.left p.left)) :
    Presieve.IsSheafFor P ((Sieve.ofTwoArrows i p).pullback f).arrows := by
  have : IsOpenImmersion i.left := hd.openImmersion
  have : Etale p.left := hd.etale
  have : Etale (fst p f).left := inferInstanceAs (Etale (pullback.fst f.left p.left))
  let sq : Square (SmoothSite S) :=
    { f₁₂ := fst (fst p f) (fst i f)
      f₁₃ := snd (fst p f) (fst i f)
      f₂₄ := fst i f
      f₃₄ := fst p f
      fac := (square (fst p f) (fst i f)).w }
  have hsq : IsDistinguished (sq.map (forget S)) :=
    inferInstanceAs (IsDistinguished
      (IsDistinguished.baseChange (squareOfArrows i.left p.left) f.left))
  rw [SquareKit.SheafExcision.pullback_pair (square i f) (square p f)]
  exact SquareKit.SheafExcision.isSheafFor_of_excision sq P (h sq hsq)

variable [CompactSpace S] [QuasiSeparatedSpace S]

/-- The empty cover and ordinary pullbacks detect sheaves on the full smoothFP site. -/
theorem isSheaf_iff_excision (P : (SmoothSite S)ᵒᵖ ⥤ Type w) :
    Presheaf.IsSheaf (topology S) P ↔
      (∀ X : SmoothSite S, IsEmpty X.left → Nonempty (Unique (P.obj (op X)))) ∧
      ∀ sq : Square (SmoothSite S), IsDistinguished (sq.map (forget S)) →
        (sq.op.map P).IsPullback := by
  constructor
  · intro h
    exact ⟨((types_isSheaf_iff_empty_and_square_matching P).mp h).1,
      fun sq _ ↦ types_excision sq P h⟩
  · rintro ⟨he, hp⟩
    exact (types_isSheaf_iff_empty_and_square_matching P).mpr ⟨he, matching_of_excision P hp⟩

/-- Precomposition along the geometric functor from S to T takes sheaves on T to S. -/
theorem isSheaf_restrict (b : T ⟶ S) (P : (SmoothSite T)ᵒᵖ ⥤ Type w)
    (h : Presheaf.IsSheaf (topology T) P) :
    Presheaf.IsSheaf (topology S) ((baseChange b).op ⋙ P) := by
  apply (isSheaf_iff_excision _).mpr
  constructor
  · intro X hX
    have : IsEmpty ((baseChange b).obj X).left :=
      ⟨fun x ↦ hX.false (pullback.fst X.hom b x)⟩
    have h₀ := Sheaf.isTerminalOfBotCover (⟨P, h⟩ : Sheaf (topology T) (Type w))
      ((baseChange b).obj X) (squareTopology_le _ (empty_mem_squareTopology _))
    exact ⟨Types.isTerminalEquivUnique _ h₀⟩
  · intro sq hd
    exact types_excision (sq.map (baseChange b)) P h

/-- Only S must be qcqs. The empty cover and forward excision on T hold for any T. -/
instance baseChange_isContinuous (b : T ⟶ S) :
    (baseChange b).IsContinuous (topology S) (topology T) where
  op_comp_isSheaf_of_types P :=
    (isSheaf_iff_isSheaf_of_type _ _).mp (isSheaf_restrict b P.obj P.property)

theorem degreewise_restrict (b : T ⟶ S) (P : (SmoothSite T)ᵒᵖ ⥤ SSet.{w})
    (h : ∀ n : SimplexCategoryᵒᵖ,
      Presheaf.IsSheaf (topology T) (P ⋙ (evaluation _ _).obj n)) (n : SimplexCategoryᵒᵖ) :
    Presheaf.IsSheaf (topology S) (((baseChange b).op ⋙ P) ⋙ (evaluation _ _).obj n) :=
  isSheaf_restrict b _ (h n)

variable (A : Type*) [Category A]

/-- Direct image on sheaves, computed by precomposition on the underlying presheaves. -/
abbrev restrictSheaf (b : T ⟶ S) : Sheaf (topology T) A ⥤ Sheaf (topology S) A :=
  (baseChange b).sheafPushforwardContinuous A _ _

def restrictSheafId (S : Scheme.{u}) [CompactSpace S] [QuasiSeparatedSpace S] :
    restrictSheaf A (𝟙 S) ≅ 𝟭 _ :=
  Functor.sheafPushforwardContinuousId' (baseChangeId S) _ _

def restrictSheafComp [CompactSpace T] [QuasiSeparatedSpace T] (b : T ⟶ S) (c : R ⟶ T) :
    restrictSheaf A c ⋙ restrictSheaf A b ≅ restrictSheaf A (c ≫ b) :=
  Functor.sheafPushforwardContinuousComp' (baseChangeComp b c).symm _ _ _ _

/-- In the universe of site objects, left Kan extension followed by sheafification
is left adjoint to restriction. No left exactness of this left adjoint is assumed. -/
def restrictAdjunction (b : T ⟶ S) :
    (sheafToPresheaf (topology S) (Type (u + 1)) ⋙ (baseChange b).op.lan ⋙
      presheafToSheaf (topology T) (Type (u + 1))) ⊣ restrictSheaf (Type (u + 1)) b :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous _ _ _ _

end AlgebraicGeometry.Motivic.SmoothSite.Nisnevich
