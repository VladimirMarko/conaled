import Examples.SmoothModeCode
import SquareKit.Internal.Cubical.SmoothExchangeSource

/-! Interpret FlatPathEquivalences at the chosen closed witness. -/
set_option warningAsError true
set_option autoImplicit false
noncomputable section
namespace Examples.SmoothExchangeSource
open CategoryTheory Limits SquareKit.Cubical.SmoothModes IndexedTree Points StageFilling
open Flat Pair Mixed Decoding SectionSpace
universe u v

theorem recover {A W : Ordinary.{u}} (p : A ⟶ W) {z : Sections (family p)}
    (s : Sections (bundled p))
    (h : ∀ {V : Ordinary.{u}} (x : V ⟶ δ (context p)),
      ∃ y : V ⟶ pullback (bundled p) (toUnit (δ (context p))),
        y ≫ pullback.fst _ _ = x ≫ toUnit _ ≫ s.val ∧ y ≫ pullback.snd _ _ = x ∧
        y ≫ evaluation (toUnit _) (𝟙 _) (family p) = x ≫ z.val) :
    unpack p s = curryRule z := by
  obtain ⟨t, rfl⟩ := (currySection (toUnit (δ (context p))) (family p)).surjective s
  obtain ⟨y, l, r, k⟩ := h (𝟙 _)
  have eq : applySection (toUnit _) (family p) (currySection (toUnit _) (family p) t) (𝟙 _) =
      𝟙 _ ≫ z.val :=
    (congrArg (· ≫ evaluation (toUnit _) (𝟙 _) (family p))
      (pullback.hom_ext ((pullback.lift_fst _ _ _).trans l.symm)
        ((pullback.lift_snd _ _ _).trans r.symm))).trans k
  have e : t = z := Subtype.ext ((cancel_epi (𝟙 _)).1 ((apply_curry _ _ _ _).symm.trans eq))
  subst t
  exact congrArg (curryRule (p := p))
    ((currySection (toUnit _) (family p)).symm_apply_apply z)

def tupleTerm : Sections (family localMap.{u}) :=
  ⟨SmoothExchangeTerm.localWitness.choose, SmoothExchangeTerm.localWitness.choose_spec.1.2.1⟩

def closed : Sections (bundled localMap.{u}) :=
  ⟨SmoothModeCode.exchangeRule.choose, SmoothModeCode.exchangeRule.choose_spec.1⟩

theorem closed_eq : unpack localMap closed.{u} = curryRule tupleTerm := by
  exact recover localMap _ SmoothModeCode.exchangeRule.choose_spec.2

theorem innerBound : SmallFibers.{u+1,u} (productMap (raw.map localMap)
    (productMap (lastArg localMap) (family localMap))) :=
  fun w => endpoints_small localMap.{u} ConstructorSpace.local_bound w

theorem represented : Gives localRule.{u} tupleTerm :=
  SmoothExchangeTerm.localWitness.choose_spec.1

open SquareKit.Cubical.Presheaf Flat.Source
section
variable {Γ : Variables.{v}} {A B X : Ordinary.{u+1}} {K L : Context.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {m : B ⟶ A} (e : IsPullback m q p (delta σ))
    (s : SmallFibers.{u+1,u} p) (P : LocalOperations p)
    (γ : Env Γ p σ ρ) (x : Bool → Expr Γ .crisp .atom)

abbrev atTerms := interpreted e P γ x (classifyLocal s P).square localRule tupleTerm represented

variable {C Y : Ordinary.{u+1}} {H : Context.{u+1}} {π : Y ⟶ δ H}
    {v' : C ⟶ δ H} {f : C ⟶ B} {τ : H ⟶ L}
    (l : IsPullback f v' q (delta τ)) (g : Y ⟶ X) (k : g ≫ ρ = π ≫ delta τ)

abbrev atChange := exchange_pre e P γ x l g k (classifyLocal s P).square localRule tupleTerm

end

inductive Vars : Zone → Ty → Type where
  | left : Vars .crisp .atom
  | right : Vars .crisp .atom

def args : Bool → Expr Vars .crisp .atom
  | false => .var .left
  | true => .var .right

def diagonal : Sub Vars Vars
  | _, _, .left => .var .left
  | _, _, .right => .var .left

example : (args true).subst diagonal ≠ args true := by
  change Expr.var Vars.left ≠ Expr.var Vars.right
  intro h
  cases h

theorem diagonal_arguments {A B X : Ordinary.{u}} {K L : Context.{u}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {m : B ⟶ A} (e : IsPullback m q p (delta σ)) (P : LocalOperations p)
    (γ : Env Vars p σ ρ) :
    Source.endpoints e P (fun y => (diagonal y).eval P γ) args =
      Source.endpoints e P γ (fun _ => args false) := by
  rw [← endpoint_subst]
  have h : (fun j => (args j).subst diagonal) = fun _ : Bool => args false := by
    funext j
    cases j <;> rfl
  rw [h]

abbrev diagonalRule {A B X : Ordinary.{u+1}} {K L : Context.{u+1}}
    {p : A ⟶ δ K} {q : B ⟶ δ L} {σ : L ⟶ K} {ρ : X ⟶ δ L}
    {m : B ⟶ A} (e : IsPullback m q p (delta σ))
    (s : SmallFibers.{u+1,u} p) (P : LocalOperations p) (γ : Env Vars p σ ρ) :=
  exchange_subst e P args (classifyLocal s P).square localRule tupleTerm diagonal γ

end Examples.SmoothExchangeSource
