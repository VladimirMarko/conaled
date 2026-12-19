import SquareKit.Internal.Cubical.SmoothZoneLifts
import Examples.SmoothOpenCode

/-! Comprehend a variable of Code at two typed ordinary arguments.
Recover its map into the selected display and substitute code-refl. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace Examples.SmoothTypedZones
open CategoryTheory Limits SquareKit.Cubical.SmoothModes Crisp Crisp.Syntax Zones
  IndexedTree Points StageFilling Mixed Decoding
universe u v
variable {α : Type v} {V : Names.{v}} {G : Context α V} (Γ : Zones.{u+1})
    (F : FlatCodes.{u+1}) (D : α → (Γ.points ⟶ F.codes)) (b : Ty α)
abbrev name : δ Γ.points ⟶ δ F.codes := delta (b.eval F D)

variable (r : Result F Γ.base D .crisp b)
theorem read_argument :
    ∃ σ : Change Γ (extendC (Γ := Γ) F.family (name Γ F D b)),
      σ.crisp = Binder.choosePoint F Γ.base D b r ∧
      σ.ordinary = Binder.argument F Γ.base D b r ∧
      σ.thenMap (dropC _ _) = unit Γ ∧
      delta σ.crisp ≫ headC _ _ = r.val := by
  have h : r.val ≫ F.family = delta (unit Γ).crisp ≫ name Γ F D b :=
    r.property.trans (Category.id_comp _).symm
  exact ⟨pairC F.family _ _ _ h, rfl, rfl, pairC_drop _ _ _ _ _, pairC_head _ _ _ _ _⟩

variable (N : PathCode F) (η : Env F Γ.base D G) {a : Ty α}
    {x y : Raw α V .ordinary} (m : HasType G x a.flat) (n : HasType G y a.flat)
abbrev code := pair F Γ.base D η m n ≫ N.code.outerCode.code
abbrev withTerm := extendO (Γ := Γ) localMap (code Γ F D N η m n)

def variableAt := headO (Γ := Γ) localMap (code Γ F D N η m n)
theorem variable_over :
    variableAt Γ F D N η m n ≫ localMap =
      (dropO (Γ := Γ) localMap (code Γ F D N η m n)).ordinary ≫ code Γ F D N η m n :=
  headO_over _ _

theorem plug_refl (R : Reflexivity N) :
    ∃ σ : Change Γ (withTerm Γ F D N η m m),
      σ.thenMap (dropO _ _) = unit Γ ∧
      σ.ordinary ≫ variableAt Γ F D N η m m =
        R.term Γ.base D η m ≫ N.code.outerCode.front := by
  have e : (R.term Γ.base D η m ≫ N.code.outerCode.front) ≫ localMap =
      (unit Γ).ordinary ≫ code Γ F D N η m m :=
    (R.named Γ.base D η m).trans (Category.id_comp _).symm
  exact ⟨pairO localMap _ _ _ e, pairO_drop _ _ _ _ _, pairO_head _ _ _ _ _⟩

abbrev forget := dropO (Γ := Γ) localMap (code Γ F D N η m n)
variable (Δ : Zones.{u+1}) (σ : Change Δ Γ)
abbrev prior := Env.pre F Γ.base D Δ.base σ.crisp σ.ordinary σ.over η

theorem code_pre :
    code Δ F (fun i => σ.crisp ≫ D i) N (prior Γ F D η Δ σ) m n =
      σ.ordinary ≫ code Γ F D N η m n := by
  rw [code, code, pair_pre, Category.assoc]

theorem variable_pre :
    let W := withTerm Δ F (fun i => σ.crisp ≫ D i) N (prior Γ F D η Δ σ) m n
    let π := forget Δ F (fun i => σ.crisp ≫ D i) N (prior Γ F D η Δ σ) m n
    ∃ l : Change W (withTerm Γ F D N η m n),
      l.thenMap (forget Γ F D N η m n) = π.thenMap σ ∧
      l.ordinary ≫ variableAt Γ F D N η m n =
        variableAt Δ F (fun i => σ.crisp ≫ D i) N (prior Γ F D η Δ σ) m n ∧
      IsPullback l.ordinary π.ordinary (forget Γ F D N η m n).ordinary σ.ordinary :=
  changeO localMap σ _ (code_pre Γ F D N η m n Δ σ)

open Flat
abbrev unpack := N.code.outerCode.decoded.lift (variableAt Γ F D N η m n)
  ((forget Γ F D N η m n).ordinary ≫ pair F Γ.base D η m n)
  ((variable_over Γ F D N η m n).trans (Category.assoc _ _ _).symm)

theorem unpack_front :
    unpack Γ F D N η m n ≫ N.code.outerCode.front = variableAt Γ F D N η m n :=
  N.code.outerCode.decoded.lift_fst _ _ _

theorem unpack_drop :
    unpack Γ F D N η m n ≫ N.code.outerCode.display =
      (forget Γ F D N η m n).ordinary ≫ pair F Γ.base D η m n :=
  N.code.outerCode.decoded.lift_snd _ _ _

theorem unpack_over :
    unpack Γ F D N η m n ≫ N.code.outerCode.display =
      pair F (withTerm Γ F D N η m n).base
        (fun i => (forget Γ F D N η m n).crisp ≫ D i)
        (prior Γ F D η _ (forget Γ F D N η m n)) m n := by
  erw [prior, pair_pre]
  exact N.code.outerCode.decoded.lift_snd _ _ _

theorem unpack_pre (l : Change (withTerm Δ F (fun i => σ.crisp ≫ D i) N (prior Γ F D η Δ σ) m n)
      (withTerm Γ F D N η m n))
    (d : l.thenMap (forget Γ F D N η m n) =
      (forget Δ F (fun i => σ.crisp ≫ D i) N (prior Γ F D η Δ σ) m n).thenMap σ)
    (v : l.ordinary ≫ variableAt Γ F D N η m n =
        variableAt Δ F (fun i => σ.crisp ≫ D i) N (prior Γ F D η Δ σ) m n) :
    l.ordinary ≫ unpack Γ F D N η m n =
      unpack Δ F (fun i => σ.crisp ≫ D i) N (prior Γ F D η Δ σ) m n := by
  apply N.code.outerCode.decoded.hom_ext
  · rw [Category.assoc, unpack_front, unpack_front, v]
  · refine (Category.assoc _ _ _).trans ((congrArg (l.ordinary ≫ ·) (unpack_drop Γ F D N η m n)).trans ?_)
    refine Eq.trans ?_ (unpack_drop Δ F _ N (prior Γ F D η Δ σ) m n).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ pair F Γ.base D η m n) (congrArg Change.ordinary d)).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (pair_pre F Γ.base D Δ.base σ.crisp σ.ordinary σ.over η m n).symm)
theorem recover_refl (R : Reflexivity N) :
    ∃ σ : Change Γ (withTerm Γ F D N η m m),
      σ.thenMap (forget Γ F D N η m m) = unit Γ ∧
      σ.ordinary ≫ unpack Γ F D N η m m = R.term Γ.base D η m := by
  obtain ⟨σ, d, h⟩ := plug_refl Γ F D N η m R
  refine ⟨σ, d, N.code.outerCode.decoded.hom_ext ?_ ?_⟩
  · exact (Category.assoc _ _ _).trans
      ((congrArg (σ.ordinary ≫ ·) (unpack_front Γ F D N η m m)).trans h)
  · refine (Category.assoc _ _ _).trans ((congrArg (σ.ordinary ≫ ·) (unpack_drop Γ F D N η m m)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ pair F Γ.base D η m m) (congrArg Change.ordinary d)).trans ?_
    exact (Category.id_comp _).trans (R.term_over Γ.base D η m).symm

end Examples.SmoothTypedZones
