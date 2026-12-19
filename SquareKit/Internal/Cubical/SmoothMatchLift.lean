import SquareKit.Internal.Cubical.SmoothMatchSquares

/-! Lift compatible valuations through both variables of the match. -/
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

variable {F ρ D π k f E}

theorem weaken {i : Zone} {a : Ty α} {x : Raw α V i} (t : HasType Γ x a) :
    ((t.wk .ordinary b.flat).eval F _ _ (environment F ρ D η b)).val =
      change (over F ρ D b) ρ (𝟙 _) (projection F ρ D b) i ≫ (t.eval F ρ D η).val := by
  refine (t.eval_wk F _ _ (prior F ρ D η b) (head F ρ D b)).trans ?_
  refine Eq.trans ?_ (t.eval_pre F ρ D _ _ _ (Category.comp_id _).symm η)
  refine Binder.compare F _ _ _ t _ (fun _ => (Category.id_comp _).symm) ?_
  intro j y
  cases j with
  | crisp => exact (Category.id_comp _).symm
  | ordinary => rfl

include hv in
theorem space_variable (i : Zone) (y : More V .ordinary i) :
    (((h.lift .ordinary b.flat) i y).eval F _ _
      (environment F π E ζ (b.subst σ.types))).val =
      change (over F π E (b.subst σ.types)) (over F ρ D b) k (onSpace b e ht) i ≫
        (environment F ρ D η b i y).val := by
  cases y with
  | old y =>
    refine (weaken ζ _ (h i y)).trans ?_
    rw [hv]
    cases i with
    | crisp => exact Category.id_comp _
    | ordinary =>
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (η .ordinary y).val) (space_drop b e ht)).trans (Category.assoc _ _ _))).symm
  | fresh =>
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ F.nextMap) (space_label b e ht))).symm

include hv in
theorem raw_variable (i : Zone) (y : More V .crisp i) :
    (((h.lift .crisp b) i y).eval F _ _
      (Binder.valuation F π E ζ (b.subst σ.types))).val =
      change (Binder.baseMap F π E (b.subst σ.types)) (Binder.baseMap F ρ D b)
        (onPoints b ht) (onRaw b e ht) i ≫ (Binder.valuation F ρ D η b i y).val := by
  cases y with
  | old y =>
    refine (Binder.weaken F π E ζ _ (h i y)).trans ?_
    rw [hv]
    cases i with
    | crisp =>
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (η .crisp y).val) (congrArg delta (point_base b ht))).trans (Category.assoc (delta (Binder.project F E (b.subst σ.types))) (delta k) _))).symm
    | ordinary =>
      exact ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (η .ordinary y).val) (raw_drop b e ht)).trans (Category.assoc _ _ _))).symm
  | fresh =>
    have l : onPoints b ht ≫ Binder.first F D b = Binder.first F E (b.subst σ.types) :=
      pullback.lift_fst _ _ _
    exact ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Flat.eval F.total) (congrArg delta l))).symm

include ht in
theorem raw_type (x : α) :
    (σ.types x).eval F (Binder.types F E (b.subst σ.types)) =
      onPoints b ht ≫ Binder.types F D b x := by
  rw [Binder.types, ← Category.assoc, point_base, Category.assoc, ← ht]
  exact Ty.eval_pre _ _ _ _

theorem space_over :
    onSpace b e ht ≫ over F ρ D b = over F π E (b.subst σ.types) ≫ delta k := by
  rw [over, ← Category.assoc, space_drop, Category.assoc, e, ← Category.assoc]

end CodeElim
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
