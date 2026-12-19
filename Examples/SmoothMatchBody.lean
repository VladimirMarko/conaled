import Examples.SmoothCodeElim
import SquareKit.Internal.Cubical.SmoothMatchAssignment

/-! A branch variable depending on the fresh crisp point and a free
ordinary endpoint. Change the type twice and compute at the first box. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothMatchBody
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax CodeTerm CodeElim
  SmoothOpenCode SmoothUnderCode IndexedTree Points StageFilling

abbrev head : HasType (extend start .ordinary A.flat) (.var (i := .ordinary) .fresh) A.flat :=
  HasType.var _
abbrev point : HasType (extend start .crisp A) (.var (i := .crisp) .fresh) A :=
  HasType.var _
abbrev declarations : Unit → Boundary (extend start .crisp A) :=
  fun _ => .ofTerms (boxed point) (right.wk .crisp A)
def openMatch : Body A declarations where
  motive := .ofTerms head (right.wk .ordinary A.flat)
  branch := .var ()
  typed := .refl _

abbrev afterFirst : Unit → Boundary (extend middle .crisp A.flat) := fun _ => mixed
def changeFirst : Assignment declarations afterFirst (firstTyped.lift .crisp A) where
  value := .var
  typed _ := .refl _

abbrev afterSecond : Unit → Boundary (extend finish .crisp A.flat.flat) :=
  fun _ => mixed.subst (secondTyped.lift .crisp A.flat)
def changeSecond : Assignment afterFirst afterSecond (secondTyped.lift .crisp A.flat) where
  value := .var
  typed _ := .refl _

abbrev later := openMatch.replace firstTyped changeFirst
abbrev last := later.replace secondTyped changeSecond

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} (R : Reflexivity N)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes)) (η : Env F ρ D middle)
    (w : Maps N (pullback ρ (delta (Binder.project F D A.flat))) Unit)
    (o : Valid _ _ (Binder.valuation F ρ D η A.flat) afterFirst w)
    (V₀ : Rule F)

include o in
theorem free_second :
    let γ := Sub.act F ρ D η firstTyped
    let v := Body.act ρ D η firstTyped A R changeFirst w
    ∃ (J : Body.Computation ρ _ γ R v openMatch V₀)
      (H : Body.Computation ρ D η R w later V₀),
      Body.termAt ρ _ γ left R v openMatch V₀ J =
        Body.termAt ρ D η (boxed pivot) R w later V₀ H ∧
      Body.termAt ρ D η (boxed pivot) R w later V₀ H =
        given ρ D η A.flat pivot ≫ w () ∧
      Valid ρ D η SmoothOpenVariable.midway (Body.atArgument ρ A.flat η w pivot) := by
  intro γ v
  obtain ⟨J⟩ := Body.calculate ρ _ γ R v
    (Body.act_valid ρ D η firstTyped A R changeFirst w o) openMatch V₀
  obtain ⟨H⟩ := Body.calculate ρ D η R w o later V₀
  exact ⟨J, H, (Body.term_subst ρ D η firstTyped A R changeFirst w openMatch left V₀ J H).symm,
    Body.compute ρ A.flat R η w pivot o later V₀ H,
    Body.valid_at ρ A.flat afterFirst η w pivot o⟩

theorem twice (ζ : Env F ρ D finish)
    (y : Maps N (pullback ρ (delta (Binder.project F D A.flat.flat))) Unit)
    (p : Valid _ _ (Binder.valuation F ρ D ζ A.flat.flat) afterSecond y) :
    let γ := Sub.act F ρ D ζ secondTyped
    let v := Body.act ρ D ζ secondTyped A.flat R changeSecond y
    let ξ := Sub.act F ρ _ γ firstTyped
    let x := Body.act ρ _ γ firstTyped A R changeFirst v
    ∃ J : Body.Computation ρ _ ξ R x openMatch V₀,
      Body.termAt ρ _ ξ left R x openMatch V₀ J =
        given ρ D ζ A.flat.flat diagonal ≫ y () := by
  intro γ v ξ x
  have a := Body.act_valid ρ D ζ secondTyped A.flat R changeSecond y p
  obtain ⟨J, H, e, _⟩ := free_second R ρ _ γ v a V₀
  obtain ⟨L⟩ := Body.calculate ρ D ζ R y p last V₀
  refine ⟨J, e.trans ?_⟩
  refine (Body.term_subst ρ D ζ secondTyped A.flat R changeSecond y later (boxed pivot) V₀ H L).symm.trans ?_
  exact Body.compute ρ A.flat.flat R ζ y diagonal p last V₀ L

abbrev selfPair : Unit → Boundary (extend start .crisp A) :=
  fun _ => .ofTerms (boxed point) (boxed point)

def selfMatch : Body A selfPair where
  motive := .ofTerms head head
  branch := .var ()
  typed := .refl _

abbrev noneLeft : Empty → Boundary (extend middle .crisp A.flat) := fun i => nomatch i

def fill : Assignment selfPair noneLeft (firstTyped.lift .crisp A) where
  value _ := .refl (boxed fresh)
  typed _ := .refl _

theorem instantiate :
    let γ := Sub.act F ρ D η firstTyped
    let v := Body.act ρ D η firstTyped A R fill (SmoothOpenVariable.empty N _)
    ∃ J : Body.Computation ρ _ γ R v selfMatch V₀,
      Body.termAt ρ _ γ left R v selfMatch V₀ J = R.term ρ D η (boxed pivot) := by
  intro γ v
  have a : Valid _ _ (Binder.valuation F ρ D η A.flat) noneLeft
      (SmoothOpenVariable.empty N _) := fun i => nomatch i
  obtain ⟨J⟩ := Body.calculate ρ _ γ R v
    (Body.act_valid ρ D η firstTyped A R fill _ a) selfMatch V₀
  obtain ⟨H⟩ := Body.calculate ρ D η R _ a (selfMatch.replace firstTyped fill) V₀
  refine ⟨J, (Body.term_subst ρ D η firstTyped A R fill _ selfMatch left V₀ J H).symm.trans ?_⟩
  exact Body.compute ρ A.flat R η _ pivot a (selfMatch.replace firstTyped fill) V₀ H

end Examples.SmoothMatchBody
