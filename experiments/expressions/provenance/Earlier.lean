import Joined
open Explanation

theorem prior {A : Type} [DecidableEq A] (c : Context A) :
    explain c (observed c) = some .earlier ∧ (observed c).inCache = false := by
  have lt : helperFirst.index < ownerFirst.index := by decide +kernel
  have miss : helperFirst.cached = false := by decide +kernel
  simp [observed, explain, lt, Nat.ne_of_lt lt, miss]
