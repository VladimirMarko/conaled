import Clients

namespace AutoClient
open Projects.P_Growth AliasClients

#count_heartbeats in
def compareOutput (n m : Nat) := user_run n == user_run m

#count_heartbeats in
def displayOutput (n : Nat) := reprStr (user_run n)

end AutoClient
