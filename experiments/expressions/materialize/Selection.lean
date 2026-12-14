import Live
import Examples.CharacterSource

/-! Separate the two literal comparisons before instantiating the
recognition test. Reducing string concatenation directly is expensive. -/
open AuthorSource
open scoped SquareKit.FiniteTheory.Script
#example_pattern

theorem read_append (a b : String) (x y z : List Char) (w : List Entry)
    (l : a = String.ofList x) (r : b = String.ofList y) (h : x ++ y = z)
    (ok : readTokens (scan z []) = some w) :
    readFile (a ++ b).toUTF8 = some w := by
  rw [read_utf8, String.toList_append, l, r, String.toList_ofList, String.toList_ofList, h, ok]

theorem left_literal : common = String.ofList leftChars := by literal_text
theorem right_literal : Variant.once.pattern = String.ofList rightChars := by literal_text
theorem lit : leftChars ++ rightChars = chars := by decide +kernel
theorem check_keys : readTokens (scan chars []) = some keys := by decide +kernel
theorem included : (keys.all fun e => decide (e ∈ Live.entries)) = true := by decide +kernel

theorem recognizes_of (v : Variant) (es ps : List Entry)
    (h : readFile (common ++ v.pattern).toUTF8 = some ps)
    (j : (ps.all fun p => decide (p ∈ es)) = true) :
    v.recognizes es = true := by
  unfold Variant.recognizes
  rw [h]
  exact j

theorem branch : Variant.once.recognizes Live.entries = true :=
  recognizes_of .once Live.entries keys
    (read_append _ _ _ _ _ _ left_literal right_literal lit check_keys) included
