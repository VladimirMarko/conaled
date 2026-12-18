import SizeRoute

set_option autoImplicit false
set_option warningAsError true
namespace Realize
open Examples.JointChoices Optimization.Joint

def select (l : Limits) (fuel : Nat) :=
  search rows (fun z => decide (Within l z)) (fee 1) fuel

theorem exact_exclusion (l : Limits) :
    select l rows.length = .excluded ↔ ¬ ∃ z, Within l z := by
  rw [select,excluded]
  constructor
  · rintro ⟨_,none⟩ ⟨z,h⟩
    exact of_decide_eq_false (none z (enumeration z)) h
  · exact fun h => ⟨le_rfl, fun z _ => decide_eq_false fun hz => h ⟨z,hz⟩⟩

theorem proposed {l : Limits} {fuel : Nat} {z : Choice}
    (h : select l fuel = .found z) : Within l z :=
  of_decide_eq_true (found _ _ _ _ h).2.1

private theorem missed :
    select ⟨5,1,some .project⟩ 0 = .unknown ∧
    select ⟨5,1,some .project⟩ 2 = .unknown ∧
    select ⟨5,1,some .project⟩ 3 = .found saved ∧
    select ⟨5,0,some .project⟩ 3 = .excluded := by decide

private theorem selected : Within ⟨5,1,some .project⟩ saved :=
  proposed missed.2.2.1

private theorem no_row : ¬ ∃ z, Within ⟨5,0,some .project⟩ z :=
  (exact_exclusion _).mp missed.2.2.2

end Realize

open Realize Examples.JointChoices

private def offer (l : Limits) (fuel : Nat) : String :=
  match select l fuel with
  | .found z => match z.val.1 with
    | .ask => "remote"
    | .localAdd => "direct"
    | .checkpoint => "saved"
  | .unknown => "unknown"
  | .excluded => "excluded"

def main (args : List String) : IO Unit := do
  let [n,c,p,f] := args | throw (IO.userError "tokens calls pin fuel")
  let some t := n.toNat? | throw (IO.userError "tokens")
  let some b := c.toNat? | throw (IO.userError "calls")
  let some fuel := f.toNat? | throw (IO.userError "fuel")
  let pin ← match p with
    | "raw" => pure (some Reader.raw)
    | "project" => pure (some Reader.project)
    | "any" => pure none
    | _ => throw (IO.userError "reader")
  IO.println (offer ⟨t,b,pin⟩ fuel)
