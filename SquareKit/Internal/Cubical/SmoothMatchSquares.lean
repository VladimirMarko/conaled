import SquareKit.Internal.Cubical.SmoothMatchContexts

/-! Maps of both pullbacks along a change of the input type. -/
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
variable {L : Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}} (π : Y ⟶ δ L)
    (k : L ⟶ K) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta k)
    {β : Type v} {W : Names.{v}} {Δ : Context β W} {σ : Sub α β V W} (h : σ.Typed Γ Δ)
    (E : β → (L ⟶ F.codes)) (ζ : Env F π E Δ)
    (ht : ∀ x, (σ.types x).eval F E = k ≫ D x)
    (hv : ∀ i y, ((h i y).eval F π E ζ).val =
      change π ρ k f i ≫ (η i y).val)

include ht in
theorem type_change :
    k ≫ b.eval F D = (b.subst σ.types).eval F E := by
  rw [Ty.eval_subst, funext ht, Ty.eval_pre]

variable {F ρ D π k f E}
include e ht in
theorem code_change : f ≫ code F ρ D b = code F π E (b.subst σ.types) := by
  erw [code, ← Category.assoc, e, Category.assoc]
  exact congrArg (fun x => π ≫ delta x) (type_change F D b k E ht)

abbrev onPoints :=
  pullback.lift (Binder.first F E (b.subst σ.types)) (Binder.project F E (b.subst σ.types) ≫ k)
    (show _ ≫ F.family.app here = _ ≫ b.eval F D by
      rw [Category.assoc, type_change F D b k E ht]
      exact pullback.condition)

theorem point_base : onPoints b ht ≫ Binder.project F D b =
    Binder.project F E (b.subst σ.types) ≫ k := pullback.lift_snd _ _ _

abbrev onRaw :=
  pullback.lift (forget F π E (b.subst σ.types) ≫ f)
    (Binder.baseMap F π E (b.subst σ.types) ≫ delta (onPoints b ht))
    (show _ ≫ ρ = _ ≫ delta (Binder.project F D b) by
      erw [Category.assoc, e, ← Category.assoc, forget, Binder.forget, pullback.condition, Category.assoc,
        Category.assoc]
      exact congrArg (fun x => Binder.baseMap F π E (b.subst σ.types) ≫ delta x) (point_base b ht).symm)

abbrev onSpace :=
  pullback.lift (projection F π E (b.subst σ.types) ≫ f) (value F π E (b.subst σ.types))
    (show _ ≫ code F ρ D b = _ ≫ Flat.display F.family by
      erw [Category.assoc, code_change b e ht]
      exact pullback.condition)

theorem raw_base :
    onRaw b e ht ≫ Binder.baseMap F ρ D b =
      Binder.baseMap F π E (b.subst σ.types) ≫ delta (onPoints b ht) := pullback.lift_snd _ _ _
theorem raw_drop :
    onRaw b e ht ≫ forget F ρ D b = forget F π E (b.subst σ.types) ≫ f := pullback.lift_fst _ _ _
theorem raw_label :
    onRaw b e ht ≫ parameter F ρ D b = parameter F π E (b.subst σ.types) := by
  change _ ≫ Binder.baseMap F ρ D b ≫ delta (Binder.first F D b) = _
  rw [← Category.assoc, raw_base, Category.assoc]
  have l : onPoints b ht ≫ Binder.first F D b = Binder.first F E (b.subst σ.types) :=
    pullback.lift_fst _ _ _
  exact congrArg (fun x => Binder.baseMap F π E (b.subst σ.types) ≫ delta x) l

theorem space_drop :
    onSpace b e ht ≫ projection F ρ D b =
      projection F π E (b.subst σ.types) ≫ f := pullback.lift_fst _ _ _
theorem space_label :
    onSpace b e ht ≫ value F ρ D b = value F π E (b.subst σ.types) := pullback.lift_snd _ _ _

end CodeElim
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
