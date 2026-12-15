import AuthorFile_Stream
namespace PrefixTrial
open Projects.P_Stream Projects.P_Policy

theorem policy : user_move = flipBit := by
  funext m b
  cases m <;> rfl

theorem installed (r : Request) :
    entry_stream.execute r = fromStart (decideWord id flipBit false) r := by
  have h := entry_stream.correct r
  change entry_stream.execute r = fromStart (decideWord id user_move false) r at h
  rw [policy] at h
  exact h

theorem resumed (r : Request) (v : Bits) :
    ask (entry_stream.execute r) v =
      if r.prefixBits.length + v.length ≤ r.budget then
        some (inspect (decideWord id flipBit false (r.prefixBits ++ v)))
      else none := by
  rw [installed, answer_exact]

end PrefixTrial
