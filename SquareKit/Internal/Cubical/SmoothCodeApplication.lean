import SquareKit.Internal.Cubical.SmoothCodeScope
import SquareKit.Internal.Cubical.SmoothCodeValuation
import SquareKit.Internal.Cubical.SmoothCodeBinder

/-! Interpret a Code body over a fresh crisp variable. Curry the section
over the actual dependent family and read the whole term on application. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open Flat.Source (Zone)
universe v
variable {α β : Type v} {V W : Names.{v}} {Γ : Context α V} {Δ : Context β W}
    {σ : Sub α β V W} {h : σ.Typed Γ Δ} {i : Zone} (j : Zone) (b : Ty α)
    {x y : Raw α V i} {a : Ty α} {m : HasType Γ x a} {n : HasType Γ y a}
variable {I J : Type v} {P : I → Boundary Γ} {Q : J → Boundary Δ}
namespace CodeTerm
variable {j b}
open CategoryTheory Limits IndexedTree Points StageFilling Mixed
noncomputable section
universe u
variable {F : FlatCodes.{u+1}} {K : Presheaf.Context.{u+1}} {X : Ordinary.{u+1}}
    (ρ : X ⟶ δ K) (D : α → (K ⟶ F.codes)) (η : Env F ρ D Γ)
    {N : PathCode F} (R : Reflexivity N)
    (w : Maps N X I) (z : Result F ρ D j b)

theorem endpoint_wk {x : Raw α V .ordinary} (m : HasType Γ x a.flat) :
    endpoint F ρ D (Env.extendBy F ρ D η z) (m.wk j b) = endpoint F ρ D η m := by
  apply F.square.hom_ext
  · erw [endpoint, FlatCodes.Value.read_map, endpoint, FlatCodes.Value.read_map]
    exact m.eval_wk F ρ D η z
  · erw [endpoint_over, endpoint_over]

theorem eval_wk (m : CodeTerm Γ I) :
    eval ρ D (Env.extendBy F ρ D η z) R w (m.wk j b) = eval ρ D η R w m := by
  cases m with
  | var => rfl
  | refl t => exact congrArg (· ≫ R.sectionMap) (endpoint_wk ρ D η z t)

theorem Valid.wk (o : Valid ρ D η P w) :
    Valid ρ D (Env.extendBy F ρ D η z) (fun i => (P i).wk j b) w := by
  intro i
  refine (o i).trans ?_
  apply pullback.hom_ext
  · erw [argsAt, pair, pullback.lift_fst, argsAt, pair, pullback.lift_fst]
    exact (endpoint_wk ρ D η z (P i).left).symm
  · erw [argsAt, pair, pullback.lift_snd, argsAt, pair, pullback.lift_snd]
    exact (endpoint_wk ρ D η z (P i).right).symm

open Binder SectionSpace
variable (b : Ty α) {y : Raw α V .crisp} (u : HasType Γ y b)
    (t : CodeTerm (extend Γ .crisp b) I)
abbrev given := argument F ρ D b (u.eval F ρ D η)
abbrev mapsUnder := restrict (Binder.forget F ρ D b) w
abbrev run := eval _ _ (valuation F ρ D η b) R (mapsUnder ρ D w b) t

theorem endpoint_plug {x : Raw α (More V .crisp) .ordinary}
    (m : HasType (extend Γ .crisp b) x a.flat) :
    endpoint F ρ D η (m.subst u.plug) =
      given ρ D η b u ≫ endpoint F _ _ (valuation F ρ D η b) m := by
  apply F.square.hom_ext
  · refine (FlatCodes.Value.read_map _).trans ((apply_body F ρ D η b u m).trans ?_)
    exact ((Category.assoc _ _ _).trans (congrArg (given ρ D η b u ≫ ·)
      (FlatCodes.Value.read_map (asFlat F _ _ (m.eval F _ _ (valuation F ρ D η b)))))).symm
  · erw [endpoint_over, Category.assoc, endpoint_over, Ty.unit]
    have q : Binder.forget F ρ D b ≫ base F ρ (a.eval F D) .ordinary =
        base F (Binder.baseMap F ρ D b) (a.eval F (Binder.types F D b)) .ordinary :=
      base_pre F ρ D _ (project F D b) _ pullback.condition .ordinary a
    erw [← q, ← Category.assoc, given, Binder.argument_over, Category.id_comp]

theorem run_plug (P : I → Boundary Γ) :
    eval ρ D η R w (t.subst (Assignment.plug u (fun i => (P i).wk .crisp b))) =
      given ρ D η b u ≫ run ρ D η R w b t := by
  cases t with
  | var i =>
    exact (((Category.assoc _ _ _).symm).trans
      ((congrArg (· ≫ w i) (Binder.argument_over F ρ D b (u.eval F ρ D η))).trans (Category.id_comp _))).symm
  | refl m =>
    exact (congrArg (· ≫ R.sectionMap) (endpoint_plug ρ D η b u m)).trans (Category.assoc _ _ _)

variable (P : I → Boundary Γ) (o : Valid ρ D η P w)
abbrev familyAt :=
  argsAt _ _ (valuation F ρ D η b) (t.boundary (fun i => (P i).wk .crisp b))

include o in
theorem run_over :
    run ρ D η R w b t ≫ N.code.outerCode.display = familyAt ρ D η b t P := by
  refine eval_over _ _ _ R _ ?_ t
  intro i
  refine (Category.assoc _ _ _).trans ((congrArg (Binder.forget F ρ D b ≫ ·) (o i)).trans ?_)
  exact (Binder.pair_wk F ρ D η b (P i).left (P i).right).symm

def sectionAt : Sections (pullback.snd N.code.outerCode.display (familyAt ρ D η b t P)) := by
  have e := (run_over ρ D η R w b t P o).trans (Category.id_comp _).symm
  exact ⟨pullback.lift _ _ e, pullback.lift_snd _ _ _⟩

abbrev applyBody :=
    applySection (Binder.forget F ρ D b) _ (currySection _ _ (sectionAt ρ D η R w b t P o))
        (given ρ D η b u) ≫ pullback.fst N.code.outerCode.display (familyAt ρ D η b t P)

theorem application :
    applyBody ρ D η R w b u t P o =
      eval ρ D η R w (t.subst (Assignment.plug u (fun i => (P i).wk .crisp b))) := by
  have z : (sectionAt ρ D η R w b t P o).val ≫ pullback.fst _ _ = run ρ D η R w b t := by
    unfold sectionAt
    exact pullback.lift_fst _ _ _
  refine (congrArg (· ≫ pullback.fst _ _) (apply_curry _ _ (sectionAt ρ D η R w b t P o) _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (given ρ D η b u ≫ ·) z).trans ?_)
  exact (run_plug ρ D η R w b u t P).symm

variable {B : Presheaf.Context.{u+1}} {Y : Ordinary.{u+1}} (π : Y ⟶ δ B)
    (l : B ⟶ K) (g : Y ⟶ X) (e : g ≫ ρ = π ≫ delta l)

theorem application_pre :
    applyBody π _ (Env.pre F ρ D π l g e η) R (restrict g w) b u t P
      (o.pre ρ D η w π l g e) = g ≫ applyBody ρ D η R w b u t P o := by
  refine (application _ _ _ _ _ _ _ _ _ _).trans ?_
  exact (eval_pre ρ D η R w π l g e _).trans (congrArg (g ≫ ·) (application _ _ _ _ _ _ _ _ _ _).symm)

variable {P} (f : Assignment P Q h) (E : β → (K ⟶ F.codes))
    (ζ : Env F ρ E Δ) (v : Maps N X J) (d : Valid ρ E ζ Q v)

theorem application_subst :
    applyBody ρ E ζ R v (b.subst σ.types) (u.subst h) (t.subst (f.lift .crisp b)) Q d =
      applyBody ρ _ (Sub.act F ρ E ζ h) R (f.act ρ E ζ R v) b u t P (f.valid ρ E ζ R v d) := by
  refine (application _ _ _ _ _ _ _ _ _ _).trans ?_
  refine (congrArg (eval ρ E ζ R v) (lift_plug u f t)).trans ?_
  exact (eval_subst f ρ E ζ R v _).trans (application _ _ _ _ _ _ _ _ _ _).symm
end
end CodeTerm
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
