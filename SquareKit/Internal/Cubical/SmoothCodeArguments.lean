import SquareKit.Internal.Cubical.SmoothCrispSemantics

/-! Read two ordinary arguments of a common Flat type. The argument map
commutes with simultaneous substitution and changes of valuation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open Flat.Source (Zone)
universe v
open CategoryTheory Limits IndexedTree Points StageFilling Flat.Source
universe u
variable {α β : Type v} {V W : Names.{v}} {i : Zone} {a : Ty α}
    {σ : Sub α β V W} {Γ : Context α V} {Δ : Context β W} {x : Raw α V i}
variable {K : Presheaf.Context.{u}} {X : Ordinary.{u}} (U : FlatCodes.{u}) (ρ : X ⟶ δ K)
    (D : α → (K ⟶ U.codes))

variable (E : β → (K ⟶ U.codes)) (η : Env U ρ E Δ) (h : σ.Typed Γ Δ)

variable {L : Presheaf.Context.{u}} {Y : Ordinary.{u}} (π : Y ⟶ δ L)
    (k : L ⟶ K) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta k)

variable (γ : Env U ρ D Γ) {y z : Raw α V .ordinary}
    (m : HasType Γ y a.flat) (n : HasType Γ z a.flat)

abbrev args (U : FlatCodes.{u}) := pullback (Flat.display U.family) (Flat.display U.family)

def endpoint (m : HasType Γ y a.flat) :=
  (asFlat U ρ D (m.eval U ρ D γ)).read

theorem endpoint_over :
    endpoint U ρ D γ m ≫ Flat.display U.family = base U ρ (a.eval U D) .ordinary :=
  FlatCodes.Value.read_over _

def pair : X ⟶ args U :=
  pullback.lift (endpoint U ρ D γ m) (endpoint U ρ D γ n)
    ((endpoint_over U ρ D γ m).trans (endpoint_over U ρ D γ n).symm)

theorem endpoint_subst :
    endpoint U ρ E η (m.subst h) =
      endpoint U ρ (fun x => (σ.types x).eval U E) (Sub.act U ρ E η h) m := by
  apply U.square.hom_ext
  · erw [endpoint, FlatCodes.Value.read_map, endpoint, FlatCodes.Value.read_map]
    exact m.eval_subst U ρ E η h
  · erw [endpoint_over, endpoint_over, Ty.eval_subst]

theorem pair_subst :
    pair U ρ E η (m.subst h) (n.subst h) =
      pair U ρ (fun x => (σ.types x).eval U E) (Sub.act U ρ E η h) m n := by
  apply pullback.hom_ext
  · erw [pair, pullback.lift_fst, pair, pullback.lift_fst]
    exact endpoint_subst U ρ E η h m
  · erw [pair, pullback.lift_snd, pair, pullback.lift_snd]
    exact endpoint_subst U ρ E η h n

theorem endpoint_pre :
    endpoint U π (fun x => k ≫ D x) (Env.pre U ρ D π k f e γ) m = f ≫ endpoint U ρ D γ m := by
  apply U.square.hom_ext
  · refine (FlatCodes.Value.read_map _).trans ((m.eval_pre U ρ D π k f e γ).trans ?_)
    exact ((Category.assoc f _ U.nextMap).trans
      (congrArg (f ≫ ·) (FlatCodes.Value.read_map (asFlat U ρ D (m.eval U ρ D γ))))).symm
  · erw [endpoint_over, Category.assoc, endpoint_over]
    exact (base_pre U ρ D π k f e .ordinary a).symm

theorem pair_pre :
    pair U π (fun x => k ≫ D x) (Env.pre U ρ D π k f e γ) m n = f ≫ pair U ρ D γ m n := by
  apply pullback.hom_ext
  · erw [pair, pullback.lift_fst, Category.assoc, pair, pullback.lift_fst]
    exact endpoint_pre U ρ D π k f e γ m
  · erw [pair, pullback.lift_snd, Category.assoc, pair, pullback.lift_snd]
    exact endpoint_pre U ρ D π k f e γ n

variable {ι : Type v} {Z : Names.{v}} {τ : Sub β ι W Z} {Θ : Context ι Z}
    (g : τ.Typed Δ Θ) (I : ι → (K ⟶ U.codes)) (ζ : Env U ρ I Θ)

theorem endpoint_paste :
    endpoint U ρ I ζ ((m.subst h).subst g) =
      endpoint U ρ I ζ (m.subst (h.paste g)) := by
  apply U.square.hom_ext
  · erw [endpoint, FlatCodes.Value.read_map, endpoint, FlatCodes.Value.read_map]
    exact m.eval_paste U ρ h g I ζ
  · erw [endpoint_over, endpoint_over, Ty.paste]
    rfl

theorem pair_paste :
    pair U ρ I ζ ((m.subst h).subst g) ((n.subst h).subst g) =
      pair U ρ I ζ (m.subst (h.paste g)) (n.subst (h.paste g)) := by
  apply pullback.hom_ext
  · erw [pair, pullback.lift_fst, pair, pullback.lift_fst]
    exact endpoint_paste U ρ h m g I ζ
  · erw [pair, pullback.lift_snd, pair, pullback.lift_snd]
    exact endpoint_paste U ρ h n g I ζ

theorem endpoint_conv (c : Conv m n) :
    endpoint U ρ D γ m = endpoint U ρ D γ n := by
  apply U.square.hom_ext
  · erw [endpoint, FlatCodes.Value.read_map, endpoint, FlatCodes.Value.read_map]
    exact c.sound U ρ D γ
  · erw [endpoint_over, endpoint_over]

end SquareKit.Cubical.SmoothModes.Crisp.Syntax
