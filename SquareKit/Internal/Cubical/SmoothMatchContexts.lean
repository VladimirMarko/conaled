import SquareKit.Internal.Cubical.SmoothCodeApplication

/-! Two pullbacks for a match at an open type. The branch lives on
the raw extension and the motive on the extension by a Flat term. -/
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
abbrev code := ρ ≫ delta (b.eval F D)
abbrev raw := delta (Binder.first F D b)
abbrev forget := Binder.forget F ρ D b
abbrev parameter := Binder.baseMap F ρ D b ≫ raw F D b
abbrev projection := pullback.fst (code F ρ D b) (Flat.display F.family)
abbrev value := pullback.snd (code F ρ D b) (Flat.display F.family)
abbrev space := pullback (code F ρ D b) (Flat.display F.family)
abbrev over := projection F ρ D b ≫ ρ

theorem leaf :
    IsPullback (forget F ρ D b) (parameter F ρ D b) (code F ρ D b)
      (Flat.box F.family ≫ Flat.display F.family) := by
  have t := constant_square (IsPullback.of_hasPullback (F.family.app here) (b.eval F D)).flip
  erw [show Flat.box F.family ≫ Flat.display F.family = Flat.raw.map F.family from leaf_over _]
  exact (IsPullback.of_hasPullback ρ (delta (Binder.project F D b))).paste_vert t

abbrev reflected := IsPullback.of_hasPullback (code F ρ D b) (Flat.display F.family)

abbrev includeRaw := pullback.lift (forget F ρ D b) (parameter F ρ D b ≫ Flat.box F.family)
  ((leaf F ρ D b).w.trans (Category.assoc _ _ _).symm)

theorem include_fst : includeRaw F ρ D b ≫ projection F ρ D b = forget F ρ D b :=
  pullback.lift_fst _ _ _
theorem include_snd : includeRaw F ρ D b ≫ value F ρ D b = parameter F ρ D b ≫ Flat.box F.family :=
  pullback.lift_snd _ _ _

def head : Result F (over F ρ D b) D .ordinary b.flat :=
  ⟨value F ρ D b ≫ F.nextMap, by
    erw [Category.assoc, F.square.w, ← Category.assoc, ← (reflected F ρ D b).w, base_flat]
    exact congrArg (· ≫ F.step) (Category.assoc _ _ _).symm⟩

def prior : Env F (over F ρ D b) D Γ
  | .crisp, x => η _ x
  | .ordinary, x =>
    ⟨projection F ρ D b ≫ (η _ x).val, by
      erw [Category.assoc, (η _ x).property]
      exact (Category.assoc _ _ _).symm⟩

def environment : Env F (over F ρ D b) D (extend Γ .ordinary b.flat) :=
  Env.extendBy F _ D (prior F ρ D η b) (head F ρ D b)

variable {z : Raw α V .ordinary} (m : HasType Γ z b.flat)
abbrev atTerm := pullback.lift (𝟙 X) (endpoint F ρ D η m)
  ((Category.id_comp _).trans (endpoint_over F ρ D η m).symm)

theorem atTerm_over : atTerm F ρ D η b m ≫ projection F ρ D b = 𝟙 _ :=
  pullback.lift_fst _ _ _

theorem atTerm_head : atTerm F ρ D η b m ≫ (head F ρ D b).val = (m.eval F ρ D η).val := by
  change _ ≫ value F ρ D b ≫ F.nextMap = _
  erw [← Category.assoc, atTerm, value, pullback.lift_snd]
  exact FlatCodes.Value.read_map _


end CodeElim
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
