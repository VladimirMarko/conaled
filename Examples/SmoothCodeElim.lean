import Examples.SmoothUnderCode
import SquareKit.Internal.Cubical.SmoothMatchNatural

/-! Eliminate a Flat term into Code z z and into a constant Code
with a free ordinary branch. Compare computation on a box. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothCodeElim
open CategoryTheory SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax CodeTerm CodeElim
  SmoothOpenCode SmoothOpenVariable IndexedTree Points StageFilling

abbrev arg : HasType (extend middle .ordinary A.flat.flat)
    (.var (i := .ordinary) .fresh) A.flat.flat := HasType.var _

def varying : Elim midway A.flat where
  motive := .ofTerms arg arg
  branch := SmoothUnderCode.body
  typed := .refl _

def constant : Elim midway A.flat where
  motive := .ofTerms ((left.subst firstTyped).wk .ordinary A.flat.flat)
    ((right.subst firstTyped).wk .ordinary A.flat.flat)
  branch := .var ()
  typed := .refl _

abbrev changed : Elim final A.flat.flat := varying.subst secondTyped close

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} (R : Reflexivity N)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes)) (η : Env F ρ D middle)
    (w : Maps N X Unit) (o : Valid ρ D η midway w)

include o in
theorem both_motives :
    ∃ (V : Rule F)
      (J : Computation ρ D η R w varying V)
      (H : Computation ρ D η R w constant V),
      termAt ρ D η (boxed pivot) R w varying V J = R.term ρ D η (boxed pivot) ∧
      termAt ρ D η (boxed pivot) R w constant V H = w () ∧
      termAt ρ D η (right.subst firstTyped) R w varying V J ≫ N.code.outerCode.display =
        pair F ρ D η (right.subst firstTyped) (right.subst firstTyped) := by
  obtain ⟨V⟩ := Flat.eliminate_local F.operations
  obtain ⟨J⟩ := calculate ρ D η R w o varying V
  obtain ⟨H⟩ := calculate ρ D η R w o constant V
  exact ⟨V, J, H, term_box ρ D η pivot R w o varying V J,
    term_box ρ D η pivot R w o constant V H,
    term_over ρ D η (right.subst firstTyped) R w varying V J⟩

theorem diagonal (ζ : Env F ρ D finish) (V : Rule F) :
    ∃ J : Computation ρ D ζ R (empty N X) changed V,
      termAt ρ D ζ (boxed SmoothOpenCode.diagonal) R (empty N X) changed V J =
        R.term ρ D ζ (boxed SmoothOpenCode.diagonal) := by
  have o : Valid ρ D ζ final (empty N X) := fun i => nomatch i
  obtain ⟨J⟩ := calculate ρ D ζ R (empty N X) o changed V
  exact ⟨J, term_box ρ D ζ SmoothOpenCode.diagonal R (empty N X) o changed V J⟩

theorem close_branch (ζ : Env F ρ D finish) (V : Rule F) :
    let γ := Sub.act F ρ D ζ secondTyped
    let c := close.act ρ D ζ R (empty N X)
    ∃ J : Computation ρ _ γ R c constant V,
      termAt ρ _ γ (right.subst firstTyped) R c constant V J =
        R.term ρ D ζ (boxed SmoothOpenCode.diagonal) := by
  intro γ c
  have o : Valid ρ D ζ final (empty N X) := fun i => nomatch i
  obtain ⟨J⟩ := calculate ρ _ γ R c (typed_close R ρ D ζ) constant V
  obtain ⟨H⟩ := calculate ρ D ζ R _ o (constant.subst secondTyped close) V
  refine ⟨J, ?_⟩
  refine (term_subst secondTyped ζ R _ close constant (right.subst firstTyped) V H J).symm.trans ?_
  exact term_box ρ D ζ SmoothOpenCode.diagonal R _ o (constant.subst secondTyped close) V H
end Examples.SmoothCodeElim
