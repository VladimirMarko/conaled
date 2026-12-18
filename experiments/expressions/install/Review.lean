import Proofs

set_option autoImplicit false
set_option warningAsError true
namespace InstalledPull

private theorem restore (xs : List Nat) : xs.reverse.reverse = xs :=
  List.reverse_reverse xs

theorem publish (e : Engine) (h : Correct e) (ns : List Nat) :
    e.read ns.reverse.reverse = expected ns := by
  rw [restore, h ns]

end InstalledPull
