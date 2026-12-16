import Joined
open Explanation

theorem together {A : Type} [DecidableEq A] (c : Context A) :
    explain c (observed c) = some .together ∧ (observed c).inCache = true := by
  have eq : helperFirst.index = ownerFirst.index := by decide +kernel
  have hit : helperFirst.cached = true := by decide +kernel
  simp [observed, explain, eq, hit]
