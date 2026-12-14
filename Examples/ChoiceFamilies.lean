import Examples.ChoiceSubstitution
import SquareKit.FirstOrderFamily
import Applications.Memoization.Dependent
import Applications.Memoization.Slots

/-! Keep every possible second choice open. Its payload type depends
on both the choice and the original unbounded input. -/
namespace SquareKit.GuardedChoices
open FirstOrderCompiler FlagPacket
open Display (Family Point)
open Internal.NestedSetting Examples.NestedSetting

def Payloads : Family interpret stage2 := fun y => Fin (eval interpret size y.val)

def picks : Family.Elements (Family.Product (G := stage1) (choice newest) Payloads) :=
  Family.curry (B := Payloads) chosen.read

theorem recover (x : Two) :
    (⟨_, Family.uncurry (B := Payloads) picks (point x)⟩ : (k : Nat) × Fin k) =
      ⟨if x.2.isLeft then x.1.1 + 2 else 1, payloadChoice x⟩ :=
  old_payload x

theorem change_picks (x : Point interpret base) :
    Family.change once Payloads x
      (Family.curry (B := Payloads ∘ (once.lift (choice newest)).act)
        (fun y => chosen.read ((once.lift (choice newest)).act y)) x) =
      picks (once.act x) :=
  Family.curry_reindex once (B := Payloads) chosen.read x

def forgetSize (y : Point interpret stage2) (v : Payloads y) := v.val

theorem change_values (x : Point interpret base)
    (xs : Family.Product (Term.subst once.raw (choice newest))
      (Payloads ∘ (once.lift (choice newest)).act) x) :
    Family.change once (A := choice newest) (fun _ => Nat) x
      (Display.Family.map (B := Payloads ∘ (once.lift (choice newest)).act) (C := fun _ => Nat)
        (fun y => forgetSize ((once.lift (choice newest)).act y)) x xs) =
    Display.Family.map (B := Payloads) (C := fun _ => Nat) forgetSize (once.act x)
      (Family.change once Payloads x xs) :=
  Family.change_map once (B := Payloads) (C := fun _ => Nat) forgetSize x xs

end SquareKit.GuardedChoices

namespace SquareKit.TableLayouts
open Applications.Memoization Representation.Dependent

def lastEntry (i : Fin 2) : Fin (i.val + 1) := ⟨i.val, Nat.lt_succ_self _⟩

def normal := Slots.representation 2
def reversed := normal.transport (Equiv.swap 0 1)

theorem same_answers :
    (tabulate normal lastEntry).lookup = (tabulate reversed lastEntry).lookup :=
  funext fun i => (lookup_tabulate normal lastEntry i).trans
    (lookup_tabulate reversed lastEntry i).symm

theorem different_storage :
    (tabulate normal lastEntry).data ≠ (tabulate reversed lastEntry).data := by
  intro h
  have bad : (0 : Fin 2) = 1 := congrArg (fun t : Slots.Data 2 _ => t.1.1) h
  exact zero_ne_one bad

end SquareKit.TableLayouts
