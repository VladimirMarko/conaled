import Entry

namespace ProviderChecks
open Trial PacketParser

example (r : Raw) : restore (save r) = r := roundTrip r
example (r : Raw) : restore (migrate r) = r := migration r

private def stored (r : Raw) (v : Bool × Nat) : Bool :=
  decide ((save r).fields = v ∧ (migrate r).fields = v ∧ restore ⟨v⟩ = r)

#guard stored (0,false) (true,2)
#guard stored (1,false) (true,3)
#guard stored (2,false) (true,4)
#guard stored (3,false) (true,5)
#guard stored (0,true) (false,5)
#guard stored (1,true) (false,6)
#guard stored (2,true) (false,7)
#guard stored (3,true) (false,8)
#guard stored (17,false) (true,19)
#guard stored (17,true) (false,22)

#guard decide (restore ⟨(true,1)⟩ = (0,false))
#guard decide (restore ⟨(false,1)⟩ = (0,true))

private def resume (s : Saved) := invoke s (interruption.drop 1)
private def cut := (invoke (migrate (0,false)) (interruption.take 1)).2

#guard decide (cut.fields = (true,3))
#guard decide (resume cut = resume (migrate (1,false)))
#guard decide ((resume cut).2.fields = (false,7))
#guard decide ((resume cut).1 ≠ (resume ⟨(true,1)⟩).1)
#guard decide ((resume ⟨(true,1)⟩).2.fields = (false,8))
#guard decide ((resume cut).1.head? ≠ (resume ⟨(false,1)⟩).1.head?)

end ProviderChecks
