import Request

set_option autoImplicit false
set_option warningAsError true
open Examples.NamedCursor ReplayRequest

theorem ReplayRequest.control : Position sample := fun l => transport rotation l sample
