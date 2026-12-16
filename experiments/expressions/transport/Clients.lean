import OrdinaryRoute
import AuthorFile_Observe
import Installed

/-! Two clients of the same bit stream can still observe its coordinates. -/
noncomputable section
namespace Clients
open CategoryTheory CategoryTheory.Limits Opposite SquareKit.ProductStreams
open SquareKit.LocallyConstantSheaf Examples.ConstantSheafStreams StreamTransport
open Projects.P_Observe

set_option autoImplicit false
set_option warningAsError true

theorem same_source : user_source = PlainRoute.source := rfl

theorem bit_at (n : Nat) :
    (Stream'.corec' user_source (0, 0)).get n = (n / 2).testBit 0 := by
  have eq := Progress.SpineObservations.corec_map user_bit Projects.P_Twin.user_step
    Projects.P_Twin.user_start
  exact (congrArg (fun s : Stream' Bool => s.get n) eq).trans
    ((Stream'.get_map _ _ _).trans (congrArg user_bit (PairCheck.coordinate n)))

universe u v
variable {C : Type u} [Category.{v} C] (F : Type ⥤ C)
    [HasBinaryProducts C] [HasProduct (fun _ : Nat => F.obj Bool)]

theorem evaluation (law : Commutes F Bool user_source) (n : Nat) :
    (unfold (F.obj Bool) (mapped F Bool user_source)).f ≫ Pi.π (fun _ : Nat => F.obj Bool) n =
      F.map (↾fun x => (Stream'.corec' user_source x).get n) := by
  unfold Commutes at law
  rw [← law]
  change (F.map (↾fun x n => (Stream'.corec' user_source x).get n) ≫ comparePower F Bool Nat) ≫ _ = _
  rw [Category.assoc, projection, ← Functor.map_comp]
  rfl

def start : Unit → Projects.P_Twin.user_State := fun _ => (0,0)

theorem read_at (law : Commutes F Bool user_source) (n : Nat) :
    F.map (↾start) ≫ (unfold (F.obj Bool) (mapped F Bool user_source)).f ≫
        Pi.π (fun _ : Nat => F.obj Bool) n =
      F.map (↾fun _ : Unit => (n / 2).testBit 0) := by
  erw [evaluation _ law n, ← Functor.map_comp]
  apply congrArg F.map
  exact ConcreteCategory.hom_ext _ _ fun _ => bit_at n

def sample : whole := ⟨fun n => (n / 2).testBit 0, trivial⟩

theorem sample_bit (n : Nat) (i : Fin n) :
    prefixSection n sample i = (Stream'.corec' user_source (0, 0)).get i.val := by
  rw [prefix_value, bit_at]
  rfl

theorem sheaf_value (n : Nat) (i : Fin n) :
    (delta space).map (↾start) ≫
        (unfold ((delta space).obj Bool) (mapped (delta space) Bool user_source)).f ≫
        Pi.π (fun _ : Nat => (delta space).obj Bool) i.val =
      (delta space).map (↾fun _ : Unit => prefixSection n sample i) :=
  read_at _ user_sheafUnfold i.val

def atBool {X : Type} (x : readers.obj X) (b : Bool) : X :=
  (show Bool ⟶ X from x) b

theorem paired_value (n : Nat) (xs : readers.obj Projects.P_Twin.user_State) (b : Bool) :
    atBool (((unfold (readers.obj Bool) (mapped readers Bool user_source)).f ≫
      Pi.π (fun _ : Nat => readers.obj Bool) n) xs) b =
      (Stream'.corec' user_source (atBool xs b)).get n := by
  rw [evaluation _ user_pairedUnfold n]
  rfl

end Clients
