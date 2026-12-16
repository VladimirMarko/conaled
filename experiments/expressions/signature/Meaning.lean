import AuthorFile_Full
import AuthorFile_Focus
import AuthorFile_Auto
import AuthorFile_Swapped

namespace Gather
open Starter Projects

def visit (step : Word → Bool → Word) (seed : Word) : Word → Word
  | [] => seed
  | b :: bs => visit step (step seed b) bs

def Meets (candidate : (Word → Bool → Word) → Bool → Word → Word → Word) : Prop :=
  ∀ step mark seed trail, candidate step mark seed trail = visit step seed trail

private theorem left (step : Word → Bool → Word) (seed trail : Word) :
    trail.foldl step seed = visit step seed trail := by
  induction trail generalizing seed with
  | nil => rfl
  | cons a as ih => exact ih _

theorem full : Meets P_Full.user_gather := fun step _ seed trail => left step seed trail
theorem focus : Meets P_Focus.user_gather := fun step _ seed trail => left step seed trail
theorem auto_display : Meets P_Auto.user_gather := fun step _ seed trail => left step seed trail

private theorem swapped : ¬ Meets P_Swapped.user_gather := by
  intro h
  have bad := h (fun xs _ => xs) false [true] []
  change ([] : Word) = [true] at bad
  contradiction

end Gather
