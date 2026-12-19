import SquareKit.Internal.Cubical.SmoothCrispSyntax
import SquareKit.Internal.Cubical.SmoothFlatCodes

/-! Interpret simultaneous substitution and the action of a map between
two-zone contexts on a typed valuation. -/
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

def Ty.eval : Ty α → (K ⟶ U.codes)
  | .var x => D x
  | .flat t => t.eval ≫ U.nextType

theorem Ty.eval_subst (a : Ty α) (θ : α → Ty β) (E : β → (K ⟶ U.codes)) :
    (a.subst θ).eval U E = a.eval U (fun x => (θ x).eval U E) := by
  induction a <;> simp [eval, subst, *]

def base (v : K ⟶ U.codes) : (i : Zone) → (domain ρ i ⟶ δ U.codes)
  | .crisp => delta v
  | .ordinary => ρ ≫ delta v

theorem base_flat (v : K ⟶ U.codes) (i : Zone) :
    base U ρ (v ≫ U.nextType) i = base U ρ v i ≫ U.step := by
  cases i
  · rfl
  · exact (Category.assoc ρ (delta v) U.step).symm

abbrev Result (i : Zone) (a : Ty α) := U.Value (base U ρ (a.eval U D) i)
abbrev Env (Γ : Context α V) := ∀ i y, Result U ρ D i (Γ i y)

def asFlat (z : Result U ρ D i a.flat) : U.Value (base U ρ (a.eval U D) i ≫ U.step) :=
  ⟨z.val, z.property.trans (base_flat U ρ _ i)⟩

def HasType.eval (γ : Env U ρ D Γ) {i : Zone} {x : Raw α V i} {a : Ty α}
    (t : HasType Γ x a) : Result U ρ D i a :=
  match t with
  | .var y => γ _ y
  | .weaken y => (y.eval γ).pre ρ
  | .box y => (y.eval γ).box
  | .counit y => (asFlat U ρ D (y.eval γ)).counit

variable (E : β → (K ⟶ U.codes)) (η : Env U ρ E Δ) (h : σ.Typed Γ Δ)

def Sub.act : Env U ρ (fun y => (σ.types y).eval U E) Γ :=
  fun i y => ⟨((h i y).eval U ρ E η).val, ((h i y).eval U ρ E η).property.trans
    (congrArg (fun v => base U ρ v i) (Ty.eval_subst U (Γ i y) σ.types E))⟩

theorem HasType.eval_subst (t : HasType Γ x a) :
    ((t.subst h).eval U ρ E η).val =
      (t.eval U ρ (fun y => (σ.types y).eval U E) (Sub.act U ρ E η h)).val := by
  induction t with
  | var y => rfl
  | weaken t ih => exact congrArg (ρ ≫ ·) ih
  | box t ih => exact congrArg (fun x => Flat.introMap U.family x ≫ U.nextMap) ih
  | @counit i x a t ih =>
    apply congrArg (· ≫ Flat.exit U.operations)
    apply U.square.hom_ext
    · erw [FlatCodes.Value.read_map, FlatCodes.Value.read_map]
      exact ih
    · exact (FlatCodes.Value.read_over _).trans ((congrArg (fun v => base U ρ v i)
        (Ty.eval_subst U a σ.types E)).trans (FlatCodes.Value.read_over _).symm)

variable {L : Presheaf.Context.{u}} {Y : Ordinary.{u}} (π : Y ⟶ δ L)
    (k : L ⟶ K) (f : Y ⟶ X) (e : f ≫ ρ = π ≫ delta k)

theorem Ty.eval_pre (a : Ty α) :
    a.eval U (fun x => k ≫ D x) = k ≫ a.eval U D := by
  induction a <;> simp [eval, *, Category.assoc]

include e in
theorem base_pre (i : Zone) (a : Ty α) :
    change π ρ k f i ≫ base U ρ (a.eval U D) i =
      base U π (a.eval U (fun x => k ≫ D x)) i := by
  rw [Ty.eval_pre]
  cases i
  · rfl
  · exact (Category.assoc f ρ (delta (a.eval U D))).symm.trans
      ((congrArg (· ≫ delta (a.eval U D)) e).trans (Category.assoc π (delta k) _))

def Env.pre (γ : Env U ρ D Γ) : Env U π (fun x => k ≫ D x) Γ :=
  fun i y => ⟨_, (Category.assoc (change π ρ k f i) (γ i y).val U.family).trans
    ((congrArg (change π ρ k f i ≫ ·) (γ i y).property).trans
      (base_pre U ρ D π k f e i (Γ i y)))⟩

theorem HasType.eval_pre (γ : Env U ρ D Γ) (t : HasType Γ x a) :
    (t.eval U π (fun x => k ≫ D x) (Env.pre U ρ D π k f e γ)).val =
      change π ρ k f i ≫ (t.eval U ρ D γ).val := by
  induction t with
  | var y => rfl
  | weaken t ih =>
    exact (congrArg (π ≫ ·) ih).trans (((Category.assoc π (delta k) _).symm).trans
      ((congrArg (· ≫ _) e.symm).trans (Category.assoc _ _ _)))
  | box t ih =>
    refine (congrArg (fun x => Flat.introMap U.family x ≫ U.nextMap) ih).trans ?_
    exact FlatCodes.Value.box_pre (t.eval U ρ D γ) k
  | @counit i x a t ih =>
    let g := change π ρ k f i
    refine Eq.trans ?_ (Category.assoc g _ (Flat.exit U.operations))
    apply congrArg (· ≫ Flat.exit U.operations)
    apply U.square.hom_ext
    · erw [FlatCodes.Value.read_map, Category.assoc, FlatCodes.Value.read_map]
      exact ih
    · erw [FlatCodes.Value.read_over, Category.assoc, FlatCodes.Value.read_over]
      exact (base_pre U ρ D π k f e i a).symm

variable {ι : Type v} {Z : Names.{v}} {τ : Sub β ι W Z} {Θ : Context ι Z}

theorem HasType.eval_ext {a' : Ty α} {x' : Raw α V i} (γ : Env U ρ D Γ)
    (t : HasType Γ x a) (t' : HasType Γ x' a') (e : x = x') (d : a = a') :
    (t.eval U ρ D γ).val = (t'.eval U ρ D γ).val := by
  subst x' a'
  rw [Subsingleton.elim t t']

variable (g : τ.Typed Δ Θ) (I : ι → (K ⟶ U.codes)) (ζ : Env U ρ I Θ)

theorem HasType.eval_paste (t : HasType Γ x a) :
    (((t.subst h).subst g).eval U ρ I ζ).val =
      ((t.subst (h.paste g)).eval U ρ I ζ).val :=
  HasType.eval_ext U ρ I ζ _ _ (Raw.paste σ τ x) (a.paste _ _)

variable {y : Raw α V i} {t : HasType Γ x a} {s : HasType Γ y a} (γ : Env U ρ D Γ)

theorem Conv.sound (c : Conv t s) :
    (t.eval U ρ D γ).val = (s.eval U ρ D γ).val := by
  induction c with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ f g => exact f.trans g
  | weaken _ ih => exact congrArg (ρ ≫ ·) ih
  | box _ ih => exact congrArg (fun x => Flat.introMap U.family x ≫ U.nextMap) ih
  | counit _ ih =>
    apply congrArg (· ≫ Flat.exit U.operations)
    apply U.square.hom_ext
    · erw [FlatCodes.Value.read_map, FlatCodes.Value.read_map]
      exact ih
    · erw [FlatCodes.Value.read_over, FlatCodes.Value.read_over]
  | beta t => exact congrArg Subtype.val (FlatCodes.Value.counit_box (t.eval U ρ D γ))

end SquareKit.Cubical.SmoothModes.Crisp.Syntax
