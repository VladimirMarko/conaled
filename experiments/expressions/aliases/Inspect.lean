import Clients
import SquareKit.Internal.GraphEmission

open Lean SquareKit.Internal.GraphEmission

run_meta do
  for n in [``Projects.P_Growth.user_State, ``Projects.P_Growth.user_run,
      ``Projects.P_Growth.user_sound, ``AliasClients.ambient, ``AliasClients.intended,
      ``PairViews.fixed, ``AliasClients.check, ``AliasClients.display,
      ``AliasClients.point] do
    let ds := dependencies (← getConstInfo n)
    logInfo m!"{n} uses {ds.eraseDups}"
