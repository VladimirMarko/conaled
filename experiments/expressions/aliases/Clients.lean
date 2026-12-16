import ChangedCheck
import Views

/-! Compare two clients under either interpretation of the alias. -/
namespace AliasClients
open Projects.P_Growth PairViews

set_option autoImplicit false

#count_heartbeats in
def localCheck (n m : Nat) :=
  let xs : List (Nat × Nat) := user_run n
  xs == user_run m

#count_heartbeats in
def localDisplay (n : Nat) :=
  let xs : List (Nat × Nat) := user_run n
  reprStr xs

#count_heartbeats in
def check (n m : Nat) := PairViews.agrees (user_run n) (user_run m)

#count_heartbeats in
def display (n : Nat) := PairIO.display (user_run n)

theorem check_eq : localCheck = check := rfl
theorem display_eq : localDisplay = display := rfl

theorem output (n : Nat) :
    display n = PairIO.display ((List.range n).map GrowthCheck.requested) :=
  congrArg PairIO.display (GrowthCheck.installed n).1

section
local instance (priority := high) right : Focus user_State := ⟨Prod.snd⟩

#count_heartbeats in
def ambient (p : Nat × Nat) := Focus.read p

def intended (p : user_State) := Focus.read p

theorem state_policy (x y : Nat) : intended (x, y) = y := rfl
theorem fixed_policy (x y : Nat) : fixed (x, y) = x := rfl
end

#count_heartbeats in
theorem point (n : Nat) (i : Fin (user_run n).length) :
    (user_run n).get i = ((List.range n).map GrowthCheck.requested).get
      (Fin.cast (congrArg List.length (GrowthCheck.installed n).1) i) :=
  List.get_of_eq (GrowthCheck.installed n).1 i

end AliasClients
