import QuoteEntry
namespace Quotes

def observe (args : List String) : Except String String := do
  let p ← entry.parse args
  return entry.display (entry.execute p)

theorem six : observe ["-", "-"] = .ok "111111" := rfl

/-- x=2, y=1 gives a=3, c=4, d=2, h=2, b=1. -/
theorem distinct_slots : observe ["10", "1"] = .ok "1111111111111111111111" := rfl

#check @agree
#check @installed
#print axioms agree
#print axioms checked
#print axioms installed
#print axioms six
#print axioms distinct_slots
#print axioms main

end Quotes
