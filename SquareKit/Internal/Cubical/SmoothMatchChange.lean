import SquareKit.Internal.Cubical.SmoothCodeValuation
import SquareKit.Internal.Cubical.SmoothCrispBinder

/-! Compare a source substitution with a commuting change of
valuations on variables, terms and pairs of ordinary arguments. -/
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

include ht hv e in
theorem restrict {i : Zone} {a : Ty α} {x : Raw α V i} (n : HasType Γ x a) :
    ((n.subst h).eval F π E ζ).val = change π ρ k f i ≫ (n.eval F ρ D η).val := by
  refine (n.eval_subst F π E ζ h).trans ?_
  refine Eq.trans ?_ (n.eval_pre F ρ D π k f e η)
  exact Binder.compare F π _ _ n _ ht hv

include ht hv e in
theorem restrict_endpoint {a : Ty α} {x : Raw α V .ordinary} (n : HasType Γ x a.flat) :
    endpoint F π E ζ (n.subst h) = f ≫ endpoint F ρ D η n := by
  apply F.square.hom_ext
  · refine (FlatCodes.Value.read_map _).trans ((restrict F ρ D η π k f e h E ζ ht hv n).trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (f ≫ ·)
      (FlatCodes.Value.read_map (asFlat F ρ D (n.eval F ρ D η))))).symm
  · erw [endpoint_over, Category.assoc, endpoint_over, Ty.eval_subst, funext ht]
    exact (base_pre F ρ D π k f e .ordinary a).symm

include ht hv e in
theorem restrict_pair (c : Boundary Γ) :
    let v := c.subst h
    pair F π E ζ v.left v.right = f ≫ pair F ρ D η c.left c.right := by
  intro v
  apply pullback.hom_ext
  · erw [pair, pullback.lift_fst, Category.assoc, pair, pullback.lift_fst]
    exact restrict_endpoint F ρ D η π k f e h E ζ ht hv c.left
  · erw [pair, pullback.lift_snd, Category.assoc, pair, pullback.lift_snd]
    exact restrict_endpoint F ρ D η π k f e h E ζ ht hv c.right


end CodeElim
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
