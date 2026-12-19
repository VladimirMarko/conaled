import Examples.SmoothOpenVariable
import SquareKit.Internal.Cubical.SmoothCodeApplication

/-! Carry a free ordinary Code variable and separately compute code-refl
on the fresh crisp variable after changing its type. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothUnderCode
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax CodeTerm
  SmoothOpenCode SmoothOpenVariable IndexedTree Points StageFilling SectionSpace
abbrev fresh : HasType (extend middle .crisp A.flat) (.var (i := .crisp) .fresh) A.flat :=
  HasType.var _
abbrev body : CodeTerm (extend middle .crisp A.flat) Unit := .refl (boxed fresh)

abbrev mixed : Boundary (extend middle .crisp A.flat) :=
  .ofTerms (boxed fresh) ((right.subst firstTyped).wk .crisp A.flat)

theorem on_boundary :
    (mixed.subst (secondTyped.lift .crisp A.flat)).subst (pivot.subst secondTyped).plug =
      (mixed.subst pivot.plug).subst secondTyped :=
  boundary_plug pivot mixed secondTyped

theorem on_body :
    (body.subst (close.lift .crisp A.flat)).subst
        (Assignment.plug (pivot.subst secondTyped) (fun i => (final i).wk .crisp A.flat.flat)) =
      (body.subst (Assignment.plug pivot (fun i => (midway i).wk .crisp A.flat))).subst close :=
  lift_plug pivot close body

theorem on_variable (j : Flat.Source.Zone) :
    (free.wk j A).subst (keep.lift j A) = (free.subst keep).wk j A.flat :=
  lift_wk keep j A free

universe u
variable {F : FlatCodes.{u+1}} {N : PathCode F} (R : Reflexivity N)
    {K : SquareKit.Cubical.Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : Unit → (K ⟶ F.codes)) (η : Env F ρ D middle)
    (w : Maps N X Unit) (o : Valid ρ D η midway w)

abbrev readBody (t : CodeTerm (extend middle .crisp A.flat) Unit) :=
  applySection (Binder.forget F ρ D A.flat) _
      (currySection _ _ (sectionAt ρ D η R w A.flat t midway o))
      (given ρ D η A.flat pivot) ≫
    pullback.fst N.code.outerCode.display (familyAt ρ D η A.flat t midway)

theorem captured :
    readBody R ρ D η w o ((free.subst keep).wk .crisp A.flat) = w () :=
  application ρ D η R w A.flat pivot _ midway o

theorem at_argument : readBody R ρ D η w o body = R.term ρ D η (boxed pivot) :=
  application ρ D η R w A.flat pivot body midway o

variable (ζ : Env F ρ D finish)
abbrev after (t : CodeTerm (extend middle .crisp A.flat) Unit) :=
  applyBody ρ D ζ R (empty N X) A.flat.flat (pivot.subst secondTyped)
    (t.subst (close.lift .crisp A.flat)) final (fun i => nomatch i)

theorem after_eq (t : CodeTerm (extend middle .crisp A.flat) Unit) :
    after R ρ D ζ t =
      readBody R ρ _ (Sub.act F ρ D ζ secondTyped)
        (close.act ρ D ζ R (empty N X)) (typed_close R ρ D ζ) t :=
  application_subst ρ R A.flat pivot t close D ζ _ (fun i => nomatch i)

theorem diagonal_terms :
    after R ρ D ζ ((free.subst keep).wk .crisp A.flat) = R.term ρ D ζ (boxed diagonal) ∧
      after R ρ D ζ body = R.term ρ D ζ (boxed diagonal) := by
  constructor
  · exact (after_eq R ρ D ζ _).trans (captured R ρ _ _ _ (typed_close R ρ D ζ))
  · refine (after_eq R ρ D ζ _).trans ((at_argument R ρ _ _ _ (typed_close R ρ D ζ)).trans ?_)
    exact (R.term_subst ρ (boxed pivot) D ζ secondTyped).symm

theorem after_change {B : SquareKit.Cubical.Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}}
    (π : Y ⟶ δ B) (l : B ⟶ K) (g : Y ⟶ X) (e : g ≫ ρ = π ≫ delta l)
    (t : CodeTerm (extend middle .crisp A.flat) Unit) :
    readBody R π _ (Env.pre F ρ D π l g e η) (restrict g w) (o.pre ρ D η w π l g e) t =
      g ≫ readBody R ρ D η w o t :=
  application_pre ρ D η R w A.flat pivot t midway o π l g e

end Examples.SmoothUnderCode
