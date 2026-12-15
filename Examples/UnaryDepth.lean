import Examples.UnaryCertificate
import Examples.UnaryCounterexample

namespace UnaryBody
open VariantCheck

def cycle (i : Fin 4) : Fin 4 :=
  if i = 0 then 1 else if i = 1 then 2 else if i = 2 then 0 else 3

def trip (f : Fin 4 → Fin 4) : Fin 4 :=
  if f 0 = 2 ∧ f 1 = 0 then 3 else f 0

def detail : Model Unit (Fin 4) := one cycle trip
def coarse : Model Unit (Fin 2) := one id sample

theorem ordinary (w : List (Option Unit)) (x : Fin 4) :
    report (detail.run w x) = coarse.run w (report x) := by
  induction w with
  | nil => rfl
  | cons op w ih =>
    have h : ∀ i, report (detail.step op i) = coarse.step op (report i) := by
      cases op <;> decide +revert
    exact (h _).trans (congrArg (coarse.step op) ih)

theorem short (w : List (Option Unit)) (h : w.length < 2) :
    Valid (Graph report) detail coarse (detail.run w) (coarse.run w) := by
  refine ⟨?_,?_⟩
  · rintro x y e
    exact (ordinary w x).trans (congrArg (coarse.run w) e)
  · match w with
    | [] => rfl
    | [none] => rfl
    | [some ()] => rfl
    | _ :: _ :: _ => simp at h

theorem long : ¬ Transfers (Graph report) detail coarse := by
  intro ok
  have impossible := ((transfers_iff _ _ _).mp ok [some (),some ()]).2
  exact absurd (show (1 : Fin 2) = 0 from impossible) (by decide)

def findFailure (a : Model Unit (Fin 4)) :=
  if h : check (fun x y => report x = y) a coarse = false then
    some (observeFailure _ _ (counter _ a coarse letters (numbers 4) (numbers 2)
      (product (maps 4) (maps 2)) h))
  else none

#eval findFailure detail
#eval findFailure (one (fun x => if x = 2 then 3 else x) inspectBoth)

#eval [id,swap,alter,cycle].map fun f =>
  (table (A := Fin 4) (one f inspectBoth) coarse).card

private def swap12 (x : Fin 4) := if x = 1 then 2 else if x = 2 then 1 else x

private def safeAlone (u : Fin 4 → Fin 4) :=
  certifies (fun x y => report x = y) (one u trip) coarse [(id,id),(u,id)]

private theorem separate :
    Transfers (fun x y => report x = y) (one swap trip) coarse ∧
    Transfers (fun x y => report x = y) (one swap12 trip) coarse :=
  ⟨sound (show safeAlone swap = true by decide +kernel),
   sound (show safeAlone swap12 = true by decide +kernel)⟩

private def both : Model Bool (Fin 4) :=
  ⟨fun j => if j then swap12 else swap, trip⟩

private def alarmModel : Model Bool (Fin 2) := ⟨fun _ => id, sample⟩

private theorem mixed : check (fun x y => report x = y) both alarmModel = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have bad := ((transfers_iff _ _ _).mp ((check_iff _ _ _).mp ok) [some true,some false]).2
  exact absurd (show (1 : Fin 2) = 0 from bad) (by decide)

private def alphabet : SquareKit.FiniteGeneration.Enumeration (Option Bool) :=
  ⟨[none,some false,some true], by decide⟩

#eval observeFailure both alarmModel (counter (fun x y => report x = y) both alarmModel
  alphabet (numbers 4) (numbers 2) (product (maps 4) (maps 2)) mixed)

end UnaryBody
