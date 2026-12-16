import StreamEquations
import Mathlib.CategoryTheory.Limits.Yoneda

/-! Take the forward comparison before asking for preservation of finality. -/
noncomputable section
namespace StreamTransport
open CategoryTheory CategoryTheory.Limits CategoryTheory.Endofunctor
open SquareKit.ProductStreams

set_option autoImplicit false
set_option warningAsError true

universe u v
variable {C : Type u} [Category.{v} C] (F : Type ⥤ C)
variable (B I : Type) [HasProduct (fun _ : I => F.obj B)]

def comparePower : F.obj (I → B) ⟶ ∏ᶜ (fun _ : I => F.obj B) :=
  F.map (Types.productIso (fun _ : I => B)).inv ≫ piComparison F (fun _ : I => B)

theorem projection (i : I) :
    comparePower F B I ≫ Pi.π (fun _ : I => F.obj B) i =
      F.map (↾fun s : I → B => s i) := by
  rw [comparePower, Category.assoc]
  erw [piComparison_comp_π, ← Functor.map_comp, Types.productIso_inv_comp_π]

theorem preserved [PreservesLimit (Discrete.functor (fun _ : I => B)) F] :
    IsIso (comparePower F B I) := by
  unfold comparePower
  infer_instance

variable [HasBinaryProducts C] [HasProduct (fun _ : Nat => F.obj B)]

def mapped {S : Type} (c : Progress.Coalgebra S B) : Coalgebra (step (F.obj B)) where
  V := F.obj S
  str := prod.lift (F.map (↾fun s => (c s).1)) (F.map (↾fun s => (c s).2))

def shifted : Progress.Coalgebra (Nat → B) B := fun s => (s 0, fun n => s (n + 1))

def comparison : mapped F B (shifted B) ⟶ coalgebra (F.obj B) where
  f := comparePower F B Nat
  h := by
    apply prod.hom_ext
    · simp only [step, prod.functor, Category.assoc, prod.map_fst, Category.comp_id,
        mapped, prod.lift_fst, coalgebra, head, projection]
      rfl
    · simp only [step, prod.functor, Category.assoc, prod.map_snd, mapped,
        prod.lift_snd_assoc, coalgebra, prod.lift_snd]
      apply Pi.hom_ext
      intro n
      simp only [Category.assoc, tail, Pi.lift_comp_π, projection, ← Functor.map_comp]
      rfl

variable {S : Type} (c : Progress.Coalgebra S B) (s : S → Stream' B)

def forward (h : Progress.Describes c s) : mapped F B c ⟶ mapped F B (shifted B) where
  f := F.map (↾fun x n => (s x).get n)
  h := by
    apply prod.hom_ext
    · simp only [step, prod.functor, Category.assoc, prod.map_fst, Category.comp_id,
        mapped, prod.lift_fst, ← Functor.map_comp]
      apply congrArg F.map
      exact ConcreteCategory.hom_ext _ _ fun x => (h x).1.symm
    · simp only [step, prod.functor, Category.assoc, prod.map_snd, mapped,
        prod.lift_snd_assoc, prod.lift_snd, ← Functor.map_comp]
      apply congrArg F.map
      exact ConcreteCategory.hom_ext _ _ fun x => (h x).2.symm

theorem natural (h : Progress.Describes c s) :
    forward F B c s h ≫ comparison F B = unfold (F.obj B) (mapped F B c) :=
  (final _).hom_ext _ _

theorem transfers :
    Nonempty (IsTerminal (mapped F B (shifted B))) ↔ IsIso (comparePower F B Nat) := by
  constructor
  · rintro ⟨h⟩
    exact comparison_iso_of_final _ (comparison F B) h
  · intro h
    let : IsIso (comparison F B).f := h
    exact ⟨finalOfComparison _ (comparison F B)⟩

end StreamTransport

namespace StreamTransport
open CategoryTheory CategoryTheory.Limits SquareKit.ProductStreams

universe u v
variable {C : Type u} [Category.{v} C] (F : Type ⥤ C)
variable (B I : Type) [HasProduct (fun _ : I => F.obj B)]

def Power : Prop := IsIso (comparePower F B I)

variable [HasBinaryProducts C] [HasProduct (fun _ : Nat => F.obj B)]

def Final : Prop := Nonempty (IsTerminal (mapped F B (shifted B)))

theorem obtain_final (h : Power F B Nat) : Final F B :=
  (transfers F B).mpr h

theorem refute_final (h : ¬ Power F B Nat) : ¬ Final F B :=
  fun claim => h ((transfers F B).mp claim)

variable {S : Type} (c : Progress.Coalgebra S B)

def Commutes : Prop :=
  forward F B c _ (Progress.describes_corec c) ≫ comparison F B =
    unfold (F.obj B) (mapped F B c)

theorem commutes : Commutes F B c :=
  natural _ _ _ _ (Progress.describes_corec c)

end StreamTransport
