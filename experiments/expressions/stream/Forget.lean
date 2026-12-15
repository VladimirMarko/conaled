import Realize
import Applications.Languages.ParserBridge

namespace LanguageDerivatives
open LanguageWitnesses
universe u
variable {α : Type u} [DecidableEq α]

theorem selected_recognition (p : Regex α) (w : List α)
    (d : Decision (witnessLanguage p w)) : d.test = recognize p w := by
  rw [← recognizers_agree]
  exact Bool.eq_iff_iff.mpr ((Decision.test_correct d).trans (Parser.parse_correct _ _).symm)

theorem recognize_resumed (p : Regex α) (n : Nat) (t : WitnessTrie (witnessLanguage p) n)
    (u : List α) (h : u.length ≤ n) (v : List α) (hv : v.length ≤ n - u.length) :
    (t.continueWith u).map (fun q => (q v hv).test) = some (recognize p (u ++ v)) := by
  rw [WitnessTrie.resume_exact t u h]
  exact congrArg some (selected_recognition p (u ++ v) _)

end LanguageDerivatives
