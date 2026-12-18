import Review
import SelectedPull
set_option autoImplicit false
set_option warningAsError true
namespace InstalledPull
theorem certified (ns : List Nat) : result ns.reverse.reverse = expected ns :=
  publish _ rich_correct ns
end InstalledPull
