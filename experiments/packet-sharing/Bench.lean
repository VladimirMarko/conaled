import Examples.PacketClassifier

open PacketReplay PacketSharing

def main (args : List String) : IO Unit := do
  let x := if args.contains "edit" then
    {installed with outputs := [none,none,some (false,false),none]} else installed
  let keys : List Key := match args.head? with
    | some "repeat" => List.replicate 16 2
    | some "all" => List.finRange 8
    | _ => [2]
  for p in [Plan.recompute,.bound,.closure,.table] do
    (← IO.getStdout).putStrLn (toString (repr (report x p keys)))
  (← IO.getStdout).putStrLn (toString (repr (delayed x .table keys)))
  (← IO.getStdout).putStrLn (toString (repr (fetch (byMap (classify x)) keys)))
