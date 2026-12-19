import SquareKit.Internal.Cubical.SmoothMatchSyntax
import SquareKit.Internal.Cubical.SmoothMatchContexts
import SquareKit.Internal.Cubical.SmoothMatchChange

/-! Compare the ordinary variable with its substitutions at an input
and on the raw branch. At a box these substitutions factor. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Mixed Flat.Source
universe u v
variable {α : Type v} {V : Names.{v}} {Γ : Context α V} {K : Presheaf.Context.{u+1}}
    {X : Ordinary.{u+1}} (F : FlatCodes.{u+1}) (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes))
    (η : Env F ρ D Γ) (b : Ty α)

namespace CodeElim
variable {z : Raw α V .ordinary} (m : HasType Γ z b.flat)
open Binder
theorem enter_over :
    includeRaw F ρ D b ≫ over F ρ D b = Binder.baseMap F ρ D b ≫ delta (project F D b) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ ρ) (include_fst F ρ D b)).trans pullback.condition)

theorem enter_head :
    includeRaw F ρ D b ≫ (head F ρ D b).val =
      Binder.baseMap F ρ D b ≫ (Binder.head F ρ D b).box.val := by
  change _ ≫ value F ρ D b ≫ _ = _ ≫ (_ ≫ Flat.box _) ≫ _
  erw [← Category.assoc, include_snd, parameter, Category.assoc, Category.assoc, Category.assoc]
  have e : Flat.raw.map (Binder.head F ρ D b).val = raw F D b := by
    change Flat.raw.map (_ ≫ Flat.eval _) = _
    erw [Flat.raw.map_comp]
    have r := constantMode.adjunction.right_triangle_components F.total
    erw [constant_unit, Category.id_comp] at r
    exact (congrArg (raw F D b ≫ ·) (congrArg delta r)).trans (Category.comp_id _)
  erw [e]
  rfl

theorem enter_variable (i : Zone) (y : More V .ordinary i) :
    (((enterTyped Γ b) i y).eval F _ _ (valuation F ρ D η b)).val =
      change (Binder.baseMap F ρ D b) (over F ρ D b) (project F D b) (includeRaw F ρ D b) i ≫
        (environment F ρ D η b i y).val := by
  cases y with
  | old y =>
    refine (HasType.eval_ext F _ _ (valuation F ρ D η b) _ (HasType.var (.old y)) rfl (Ty.unit _)).trans ?_
    cases i with
    | crisp => rfl
    | ordinary =>
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (η .ordinary y).val) (include_fst F ρ D b))).symm
  | fresh =>
    refine (HasType.eval_ext F _ _ (valuation F ρ D η b) _
      (boxed (HasType.var (Γ := extend Γ .crisp b) .fresh)) rfl (Ty.unit _)).trans ?_
    exact (enter_head F ρ D b).symm

theorem plug_variable (i : Zone) (y : More V .ordinary i) :
    ((m.plug i y).eval F ρ D η).val =
      change ρ (over F ρ D b) (𝟙 _) (atTerm F ρ D η b m) i ≫
        (environment F ρ D η b i y).val := by
  cases y with
  | old y =>
    refine (HasType.eval_ext F ρ D η _ (HasType.var y) rfl (Ty.unit _)).trans ?_
    cases i with
    | crisp => exact (Category.id_comp _).symm
    | ordinary => exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (η .ordinary y).val) (atTerm_over F ρ D η b m)).trans (Category.id_comp _))).symm
  | fresh =>
    refine (HasType.eval_ext F ρ D η _ m rfl (Ty.unit _)).trans ?_
    exact (atTerm_head F ρ D η b m).symm

variable (c : Boundary (extend Γ .ordinary b.flat))
theorem atTerm_pair :
    let v := c.subst m.plug
    pair F ρ D η v.left v.right = atTerm F ρ D η b m ≫
      pair F _ _ (environment F ρ D η b) c.left c.right := by
  refine restrict_pair _ _ _ _ _ (𝟙 _) _ ?_ m.plug _ _ (fun _ => (Category.id_comp _).symm)
    (plug_variable F ρ D η b m) c
  erw [over, ← Category.assoc, atTerm_over, Category.id_comp]

theorem enter_pair :
    let v := c.subst (enterTyped Γ b)
    pair F _ _ (valuation F ρ D η b) v.left v.right = includeRaw F ρ D b ≫
      pair F _ _ (environment F ρ D η b) c.left c.right :=
  restrict_pair _ _ _ _ _ _ _ (enter_over F ρ D b) (enterTyped Γ b) _ _
    (fun _ => rfl) (enter_variable F ρ D η b) c
variable {y : Raw α V .crisp} (t : HasType Γ y b)
theorem at_box :
    atTerm F ρ D η b (boxed t) =
      argument F ρ D b (t.eval F ρ D η) ≫ includeRaw F ρ D b := by
  apply pullback.hom_ext
  · erw [Category.assoc, atTerm, pullback.lift_fst, includeRaw, pullback.lift_fst]
    exact (Binder.argument_over _ _ _ _ _).symm
  · erw [Category.assoc, atTerm, pullback.lift_snd, includeRaw, pullback.lift_snd]
    erw [endpoint_box]
    erw [parameter, Category.assoc (Binder.baseMap F ρ D b), ← Category.assoc (argument F ρ D b _),
      argument_base, Category.assoc ρ, ← Category.assoc (delta (choosePoint F ρ D b _))]
    have k : choosePoint F ρ D b (t.eval F ρ D η) ≫ Binder.first F D b =
        (t.eval F ρ D η).val.app here := pullback.lift_fst _ _ _
    exact congrArg (fun z => ρ ≫ delta z ≫ Flat.box F.family) k.symm

end CodeElim
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
