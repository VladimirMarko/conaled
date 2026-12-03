import Applications.Geometry.Nisnevich.DistinguishedSquare
import SquareKit.SheafExcision
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-! Ordinary sheaf excision for distinguished squares. Both covering families
are derived from geometry; coefficient universes remain independent. -/
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Nisnevich
universe u uA vA w
variable (sq : Square Scheme.{u}) [IsDistinguished sq]
variable {A : Type uA} [Category.{vA} A] (F : Scheme.{u}ᵒᵖ ⥤ A)

/-- A Nisnevich sheaf carries a distinguished square to an ordinary pullback. -/
lemma sheaf_excision (hF : Presheaf.IsSheaf topology F) : (sq.op.map F).IsPullback :=
  SquareKit.SheafExcision.excision sq (IsDistinguished.cartesian) hF
    (IsDistinguished.covering sq) (IsDistinguished.self_overlap_covering sq)

/-- The universal amalgamation of a compatible cone. -/
def glue (hF : Presheaf.IsSheaf topology F)
    (s : PullbackCone (F.map sq.f₁₂.op) (F.map sq.f₁₃.op)) : s.pt ⟶ F.obj (op sq.X₄) :=
  (sheaf_excision sq F hF).isLimit.lift s

@[reassoc (attr := simp)]
lemma glue_left (hF : Presheaf.IsSheaf topology F)
    (s : PullbackCone (F.map sq.f₁₂.op) (F.map sq.f₁₃.op)) :
    glue sq F hF s ≫ F.map sq.f₂₄.op = s.fst :=
  (sheaf_excision sq F hF).isLimit.fac s WalkingCospan.left

@[reassoc (attr := simp)]
lemma glue_right (hF : Presheaf.IsSheaf topology F)
    (s : PullbackCone (F.map sq.f₁₂.op) (F.map sq.f₁₃.op)) :
    glue sq F hF s ≫ F.map sq.f₃₄.op = s.snd :=
  (sheaf_excision sq F hF).isLimit.fac s WalkingCospan.right

lemma glue_unique (hF : Presheaf.IsSheaf topology F)
    (s : PullbackCone (F.map sq.f₁₂.op) (F.map sq.f₁₃.op))
    (m : s.pt ⟶ F.obj (op sq.X₄))
    (hl : m ≫ F.map sq.f₂₄.op = s.fst) (hr : m ≫ F.map sq.f₃₄.op = s.snd) :
    m = glue sq F hF s := by
  apply PullbackCone.IsLimit.hom_ext (sheaf_excision sq F hF).isLimit
  · exact hl.trans (glue_left sq F hF s).symm
  · exact hr.trans (glue_right sq F hF s).symm

/-- Arbitrary type-valued coefficients are a specialization of the categorical result. -/
lemma types_excision (P : Scheme.{u}ᵒᵖ ⥤ Type w) (hP : Presheaf.IsSheaf topology P) :
    (sq.op.map P).IsPullback := sheaf_excision sq P hP

/-- Degreewise ordinary excision for simplicial presheaves, without asserting homotopy descent. -/
lemma degreewise_excision (P : Scheme.{u}ᵒᵖ ⥤ SSet.{w})
    (hP : ∀ n : SimplexCategoryᵒᵖ,
      Presheaf.IsSheaf topology (P ⋙ (evaluation _ _).obj n)) (n : SimplexCategoryᵒᵖ) :
    (sq.op.map (P ⋙ (evaluation _ _).obj n)).IsPullback :=
  sheaf_excision sq _ (hP n)

/-- Native Mayer-Vietoris packaging uses its own sheafification universe contract. -/
def mayerVietoris [HasWeakSheafify topology.{u} (Type u)] :
    topology.{u}.MayerVietorisSquare := by
  have : Mono sq.f₁₃ := (IsDistinguished.cartesian (sq := sq)).mono_f₁₃
  exact GrothendieckTopology.MayerVietorisSquare.mk' sq (fun F ↦ sheaf_excision sq F.obj F.property)
end AlgebraicGeometry.Nisnevich
