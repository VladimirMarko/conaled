import Compare

open Supplier Frontier SquareKit.Author Display

theorem checked : verify reference installed roots [] Before.keys = true := by decide +kernel

theorem whole : ∀ n, Reach reference roots [] n → Same reference installed n :=
  sound checked

theorem result (w : Word) : request pushTail w = expected w :=
  (criterion ..).mpr rfl

example : verify reference installed roots [] [] = false := by decide +kernel

example : diagnose reference installed (Before.keys.erase ``payload) ``innerTail =
    some (.omitted ``payload) := by decide +kernel

example : diagnose reference (fun _ => none) Before.keys ``pushTail =
    some .missingLive := by decide +kernel

example : diagnose (fun _ => reference ``payload) installed Before.keys ``pushTail =
    some .wrongKey := by decide +kernel
