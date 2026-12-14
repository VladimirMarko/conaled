import Live
import Examples.CharacterSource

open AuthorSource
open scoped SquareKit.FiniteTheory.Script

def current := include_str "input.forms"

theorem same_text : current = Live.text := by literal_text
theorem spelling : Live.text = String.ofList Live.letters := by literal_text

theorem syntax_ok : readTokens (scan Live.letters []) = some Live.entries := by decide +kernel

theorem reading_of (h : readTokens (scan Live.letters []) = some Live.entries) :
    readFile current.toUTF8 = some Live.entries := by
  rw [read_utf8, same_text, spelling, String.toList_ofList]
  exact h

theorem reading : readFile current.toUTF8 = some Live.entries := reading_of syntax_ok
