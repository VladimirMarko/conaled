import Provider
import Examples.PacketDiscovery

open PacketParser.Quotient Trial PacketDiscovery PacketReplay Examples.Lexical

#eval detail lookup
#eval preference.map fun p =>
  [Mode.branch, .exact].map fun m => (p, m, search (packet p) m [m])
#check Trial.roundTrip
#check PacketReplay.direct_checked
