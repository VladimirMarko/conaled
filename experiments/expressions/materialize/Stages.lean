import Receipt

/-! Check producer-proposed token boundaries and grouping separately.
Both routes have the same conclusion about the ordered entry list. -/

open Lean AuthorSource Elab Command

deriving instance ToExpr for Form

/-- Independent producer from the original runtime validator. -/
private def legacyTokens (s : String) : List String :=
  let spaced := (s.replace "(" " ( ").replace ")" " ) "
  ((spaced.map fun c => if c = '\n' || c = '\r' || c = '\t' then ' ' else c).splitOn " ").filter
    (!·.isEmpty)

elab "#witness" : command => do
  let s ← IO.FS.readFile "evidence.forms"
  let ts := legacyTokens s
  unless ts == scan s.toList [] do throwError "scanner disagrees with former tokenizer"
  for v in [Variant.once, Variant.twice] do
    let pattern := common ++ v.pattern
    unless legacyTokens pattern == scan pattern.toList [] do throwError "pattern disagreement"
  let some fs := group ts [[]] | throwError "groups"
  install `tokens (mkApp (mkConst ``List [.zero]) (mkConst ``String)) (toExpr ts)
  install `groups (mkApp (mkConst ``List [.zero]) (mkConst ``Form)) (toExpr fs)
#witness

theorem scanned : scan Live.letters [] = tokens := by decide +kernel
theorem grouped : group tokens [[]] = some groups := by
  -- As in literal_text, retain ordinary reflexivity as the proof.
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    let some (_, l, r) := (← goal.getType).eq? | throwError "not equality"
    unless Kernel.isDefEqGuarded (← getEnv) {} l r do throwError "mismatched grouping"
    goal.assign (← Meta.mkEqRefl r)
theorem entries : readForms groups = some Live.entries := by decide +kernel

theorem observed : readTokens (scan Live.letters []) = some Live.entries := by
  unfold readTokens
  rw [scanned, grouped]
  exact entries

theorem staged_success : AuthorSource.check base live current.toUTF8 = .ok ⟨.once, 53⟩ :=
  accept_once (reading_of observed) accepted branch (by decide +kernel)

-- Concatenating these words reconstructs the same characters, but
-- an adjacent pair of identifiers requires a separator.
example : scan "nilIndex".toList [] ≠ ["nil", "Index"] := by decide +kernel
