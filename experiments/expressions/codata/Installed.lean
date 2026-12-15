import StreamViews
import AuthorFile_Twin
import Baseline

/-! Independent statements about the installed initial entries. -/

set_option autoImplicit false
set_option warningAsError true

namespace PairCheck
open Projects.P_Twin Progress

def answer (i : Nat) := (i / 2, (i + 1) / 2)

theorem transition (x y : Nat) :
    user_step (x, y) = ((x, y), (y, x + 1)) ∧
    Twin.step (x, y) = ((x, y), (y, x + 1)) := ⟨rfl, rfl⟩

theorem installed (n : Nat) :
    entry_twin.execute n = (List.range n).map answer ∧
    Twin.entry.execute n = (List.range n).map answer :=
  ⟨entry_twin.correct n, Twin.entry.correct n⟩

theorem coordinate (i : Nat) :
    (Stream'.corec' user_step user_start).get i = answer i :=
  at_time user_step user_halves user_halves user_square i

theorem transposed (i : Nat) :
    StreamViews.run true (StreamViews.fields user_step user_start) i = answer i :=
  (StreamViews.coordinate _ _ _).trans (coordinate i)

theorem inconsistent :
    StreamViews.run false (StreamViews.fields user_step user_start) 1 ≠ answer 1 :=
  StreamViews.incoherent user_step user_start (by
    change ((0, 0) : Nat × Nat) ≠ (0, 1)
    decide)

def total (p : Nat × Nat) := p.1 + p.2

theorem consumed (i : Nat) :
    StreamViews.command (Stream'.corec' user_step user_start) i Nat total = i := by
  unfold StreamViews.command
  rw [coordinate]
  change i / 2 + (i + 1) / 2 = i
  omega

def flipped (p : Nat × Nat) := (p, (p.2 + 1, p.1))

theorem flip_prefix (n : Nat) :
    Progress.unfold flipped (0, 0) n = (entry_twin.execute n).map Prod.swap :=
  unfold_transport user_step flipped Prod.swap Prod.swap (fun _ => rfl) user_start n

theorem same_totals (n : Nat) :
    (Progress.unfold flipped (0, 0) n).map total = (entry_twin.execute n).map total := by
  rw [flip_prefix]
  have commutes (xs : List (Nat × Nat)) : (xs.map Prod.swap).map total = xs.map total := by
    rw [List.map_map]
    exact congrArg (fun f => xs.map f) (show total ∘ Prod.swap = total from
      funext fun p => Nat.add_comm p.2 p.1)
  exact commutes _

theorem wrong_second : Progress.unfold flipped (0, 0) 2 ≠ entry_twin.execute 2 := by
  change [(0,0),(1,0)] ≠ [(0,0),(0,1)]
  decide

/-- No observation on this orbit can detect a policy change above the diagonal. -/
def altered (p : Nat × Nat) := if p.2 < p.1 then (p, (0, 0)) else user_step p

theorem same_orbit (n : Nat) : Progress.unfold altered (0, 0) n = entry_twin.execute n := by
  rw [(installed n).1]
  apply prefix_by_time altered answer answer
  intro i
  have h : ¬ (answer i).2 < (answer i).1 := by
    unfold answer
    simp only
    omega
  exact (ite_eq_right h).trans (user_square i)

theorem different_policy : altered (1, 0) ≠ user_step (1, 0) := by
  change ((1, 0), (0, 0)) ≠ ((1, 0), (0, 2))
  decide
end PairCheck

namespace PairCheck
open Projects.P_Twin Progress Progress.StreamViews

theorem same_consumers :
    command (Stream'.corec' altered (0, 0)) = command (Stream'.corec' user_step user_start) := by
  apply (commands_eq_iff _ _).mpr
  apply Stream'.take_theorem
  intro n
  exact (SpineObservations.unfold_eq_take_corec altered (0, 0) n).symm.trans
    ((same_orbit n).trans (SpineObservations.unfold_eq_take_corec user_step user_start n))

/-- In this view even the consumer result type can vary. -/
theorem observer_implementation :
    ∃ u : Stream' (Nat × Nat),
      (fun i _ k => k (StreamViews.run true (fields user_step user_start) i)) = command u := by
  apply (representable_iff _).mpr
  intros
  rfl

open CategoryTheory SquareKit.ProductStreams

theorem into_power :
    (describes_corec user_step).morphism ≫ functionComparison user_State =
      SquareKit.ProductStreams.unfold user_State (Describes.machine user_step) :=
  (describes_corec user_step).comparison

end PairCheck
