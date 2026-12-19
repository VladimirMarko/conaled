import SquareKit.Internal.Cubical.SmoothCrispScope
import SquareKit.Internal.Cubical.SmoothCrispSemantics
import SquareKit.Internal.Cubical.SmoothSectionCurry

/-! Adding a crisp variable pulls back the ordinary context. Compare
substitution into a body with evaluation of its curried section. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax
open CategoryTheory Limits IndexedTree Points StageFilling Flat.Source
universe u v
variable {α β : Type v} {V W : Names.{v}} {i j : Zone} {a b : Ty α}
    {σ : Sub α β V W} {Γ : Context α V} {Δ : Context β W} {x : Raw α V i}

variable {K : Presheaf.Context.{u}} {X : Ordinary.{u}} (U : FlatCodes.{u}) (ρ : X ⟶ δ K)
    (D : α → (K ⟶ U.codes)) (γ : Env U ρ D Γ) (z : Result U ρ D j b)

def Env.extendBy (γ : Env U ρ D Γ) (z : Result U ρ D j b) :
    Env U ρ D (extend Γ j b)
  | _, .old x => γ _ x
  | _, .fresh => z

theorem HasType.eval_wk (t : HasType Γ x a) :
    ((t.wk j b).eval U ρ D (Env.extendBy U ρ D γ z)).val = (t.eval U ρ D γ).val := by
  induction t with
  | var y =>
    exact HasType.eval_ext U ρ D (Env.extendBy U ρ D γ z) _
      (HasType.var (Γ := extend Γ j b) (.old y)) rfl rfl
  | weaken t ih =>
    refine (HasType.eval_ext U ρ D (Env.extendBy U ρ D γ z) _
      (HasType.weaken (t.wk j b)) rfl rfl).trans ?_
    exact congrArg (ρ ≫ ·) ih
  | box t ih =>
    refine (HasType.eval_ext U ρ D (Env.extendBy U ρ D γ z) _
      (HasType.box (t.wk j b)) rfl rfl).trans ?_
    exact congrArg (fun x => Flat.introMap U.family x ≫ U.nextMap) ih
  | counit t ih =>
    refine (HasType.eval_ext U ρ D (Env.extendBy U ρ D γ z) (t.counit.wk j b)
      (HasType.counit (t.wk j b)) (by simp [Raw.subst, Syntax.wk, Ty.unit]) rfl).trans ?_
    apply congrArg (· ≫ Flat.exit U.operations)
    apply U.square.hom_ext
    · erw [FlatCodes.Value.read_map, FlatCodes.Value.read_map]
      exact ih
    · erw [FlatCodes.Value.read_over, FlatCodes.Value.read_over]

namespace Binder
variable (b : Ty α)
abbrev project := pullback.snd (U.family.app here) (b.eval U D)
abbrev first := pullback.fst (U.family.app here) (b.eval U D)
abbrev forget := pullback.fst ρ (delta (project U D b))
abbrev baseMap := pullback.snd ρ (delta (project U D b))
abbrev types (x : α) := project U D b ≫ D x

def head : Result U (baseMap U ρ D b) (types U D b) .crisp b :=
  ⟨delta (first U D b) ≫ Flat.eval U.total, by
    have o := Flat.eval_over U.family
    have k : first U D b ≫ U.family.app here = project U D b ≫ b.eval U D := pullback.condition
    erw [Category.assoc, o, base, Ty.eval_pre]
    exact congrArg delta k⟩

abbrev prior :=
  Env.pre U ρ D (baseMap U ρ D b) (project U D b) (forget U ρ D b)
    (pullback.condition) γ

def valuation : Env U (baseMap U ρ D b) (types U D b) (extend Γ .crisp b) :=
  Env.extendBy U _ _ (prior U ρ D γ b) (head U ρ D b)

theorem weaken (t : HasType Γ x a) :
    ((t.wk .crisp b).eval U _ _ (valuation U ρ D γ b)).val =
      change (baseMap U ρ D b) ρ (project U D b) (forget U ρ D b) i ≫ (t.eval U ρ D γ).val :=
  (t.eval_wk U _ _ (prior U ρ D γ b) (head U ρ D b)).trans
    (t.eval_pre U ρ D _ _ _ pullback.condition γ)

variable (r : Result U ρ D .crisp b)
theorem raw_over : r.val.app here ≫ U.family.app here = b.eval U D :=
  NatTrans.congr_app r.property here

abbrev choosePoint := pullback.lift (r.val.app here) (𝟙 K)
  ((raw_over U ρ D b r).trans (Category.id_comp _).symm)

theorem choose_over : choosePoint U ρ D b r ≫ project U D b = 𝟙 K :=
  pullback.lift_snd _ _ _

theorem head_at : delta (choosePoint U ρ D b r) ≫ (head U ρ D b).val = r.val := by
  have h : choosePoint U ρ D b r ≫ first U D b = r.val.app here := pullback.lift_fst _ _ _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun v => delta v ≫ Flat.eval U.total) h).trans (Flat.raw_eval r.val))

abbrev argument := pullback.lift (𝟙 X) (ρ ≫ delta (choosePoint U ρ D b r))
  (show 𝟙 X ≫ ρ = (ρ ≫ delta (choosePoint U ρ D b r)) ≫ delta (project U D b) by
    erw [Category.id_comp, Category.assoc]
    exact (Category.comp_id _).symm.trans (congrArg (fun f => ρ ≫ delta f) (choose_over U ρ D b r).symm))

theorem argument_over : argument U ρ D b r ≫ forget U ρ D b = 𝟙 X :=
  pullback.lift_fst _ _ _

theorem argument_base : argument U ρ D b r ≫ baseMap U ρ D b =
    ρ ≫ delta (choosePoint U ρ D b r) :=
  pullback.lift_snd _ _ _

theorem compare (t : HasType Γ x a) {D' : α → (K ⟶ U.codes)} (γ' : Env U ρ D' Γ)
    (w : ∀ x, D x = D' x) (k : ∀ i y, (γ i y).val = (γ' i y).val) :
    (t.eval U ρ D γ).val = (t.eval U ρ D' γ').val := by
  have p := funext w
  subst D'
  have j : γ = γ' := funext fun i => funext fun y => Subtype.ext (k i y)
  rw [j]

def previous (r : Result U ρ D .crisp b) :=
  Env.pre U (baseMap U ρ D b) (types U D b) ρ (choosePoint U ρ D b r) (argument U ρ D b r)
    (argument_base U ρ D b r) (valuation U ρ D γ b)

theorem previous_old (y : V i) :
    (previous U ρ D γ b r i (.old y)).val = (γ i y).val := by
  change change ρ (baseMap U ρ D b) (choosePoint U ρ D b r) (argument U ρ D b r) i ≫
    change (baseMap U ρ D b) ρ (project U D b) (forget U ρ D b) i ≫ _ = _
  rw [← Category.assoc]
  cases i with
  | crisp =>
    exact (congrArg (fun v => delta v ≫ (γ .crisp y).val) (choose_over U ρ D b r)).trans (Category.id_comp _)
  | ordinary =>
    exact (congrArg (· ≫ (γ .ordinary y).val) (argument_over U ρ D b r)).trans (Category.id_comp _)

variable {y : Raw α V .crisp} (u : HasType Γ y b)
    {z : Raw α (More V .crisp) i} (t : HasType (extend Γ .crisp b) z a)

theorem apply_body :
    ((t.subst u.plug).eval U ρ D γ).val =
      change ρ (baseMap U ρ D b) (choosePoint U ρ D b (u.eval U ρ D γ))
        (argument U ρ D b (u.eval U ρ D γ)) i ≫
      (t.eval U _ _ (valuation U ρ D γ b)).val := by
  let r := u.eval U ρ D γ
  refine (t.eval_subst U ρ D γ u.plug).trans ?_
  refine Eq.trans ?_ (t.eval_pre U _ _ ρ _ _ (argument_base U ρ D b r) (valuation U ρ D γ b))
  apply compare
  · intro x
    exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ D x)
      (choose_over U ρ D b r)).trans (Category.id_comp _))).symm
  · intro k w
    cases w with
    | old m =>
      refine Eq.trans ?_ (previous_old U ρ D γ b r m).symm
      exact HasType.eval_ext U ρ D γ (u.plug _ (.old m)) (HasType.var m) rfl (Ty.unit _)
    | fresh =>
      refine Eq.trans ?_ (head_at U ρ D b r).symm
      exact HasType.eval_ext U ρ D γ (u.plug _ .fresh) u rfl (Ty.unit _)

open SectionSpace
variable {z : Raw α (More V .crisp) .ordinary}
    (t : HasType (extend Γ .crisp b) z a)

abbrev resultName (a : Ty α) :=
  base U (baseMap U ρ D b) (a.eval U (types U D b)) .ordinary

def body : Sections (pullback.snd U.family (resultName U ρ D b a)) := by
  let v := t.eval U _ _ (valuation U ρ D γ b)
  let h := IsPullback.of_hasPullback U.family (resultName U ρ D b a)
  exact ⟨h.lift v.val (𝟙 _) (v.property.trans (Category.id_comp _).symm), h.lift_snd _ _ _⟩

def abstractBody :=
  currySection (forget U ρ D b) _ (body U ρ D γ b t)

theorem application :
    applySection (forget U ρ D b) _ (abstractBody U ρ D γ b t)
        (argument U ρ D b (u.eval U ρ D γ)) ≫
      pullback.fst U.family (resultName U ρ D b a) =
        ((t.subst u.plug).eval U ρ D γ).val := by
  erw [abstractBody, apply_curry, Category.assoc, body, IsPullback.lift_fst]
  exact (apply_body U ρ D γ b u t).symm

end Binder
end SquareKit.Cubical.SmoothModes.Crisp.Syntax
