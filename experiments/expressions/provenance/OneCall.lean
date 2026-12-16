import Joined

open Explanation

theorem at_requested : AtCall snap root ⟨site,auxName⟩ [] entries :=
  at_call expanded
