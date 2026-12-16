import First

namespace Passage.Trial
open SquareKit SquareKit.Internal.DependentJudgments.Contextual
open SquareKit.Internal.DependentJudgments.Contextual.Reference

inductive Point where
  | x | y | z
  deriving DecidableEq, Repr

inductive Path where
  | p | q | r | s | t
  deriving DecidableEq, Repr

open Point Path

def trial : Chart Point Path where
  src
    | p => x
    | q | s | t => y
    | r => z
  dst
    | p | s | t => y
    | q => z
    | r => x

abbrev Script := List (Line Point Path)

variable {V : Type} {Ξ : List (Declaration V)} {Γ A B u : Expression V}
  {goal : Request Path} {src : Script}

noncomputable def run (d : Assignment Ξ Γ A B trial)
    (hu : Derives Ξ (.has (.tm Γ (d.fiber x)) u))
    (ok : check goal x x trial ["v"] src) :=
  certify d ok hu

def pointName : Point → String
  | x => "x"
  | y => "y"
  | z => "z"

def pathName : Path → String
  | p => "p"
  | q => "q"
  | r => "r"
  | s => "s"
  | t => "t"

def role (v : Visit Path) : String :=
  match v.begins with
  | none => "no call starts here"
  | some name => "start of " ++ name

def display (word : List Path) (n : Nat) : String :=
  match word[n]? with
  | none => "end"
  | some a => s!"{pathName a} from {pointName (trial.src a)} to {pointName (trial.dst a)}"

def report (goal : Request Path) (src : Script) : Option String :=
  let actual := visits src
  let labels := actual.map Visit.label
  match first goal.order labels with
  | some n => some s!"step {n+1}, expected {display goal.order n}, found {display labels n}"
  | none =>
    if trial.resolve ["v"] x src != some x then some "invalid endpoint or unavailable call"
    else if actual[goal.index]? != some goal.selected then
      let seen := (actual[goal.index]?.map role).getD "end"
      some s!"step {goal.index+1}, expected {role goal.selected} on {pathName goal.selected.label}, found {seen}"
    else none

theorem report_exact (g : Request Path) (source : Script) :
    report g source = none ↔ check g x x trial ["v"] source := by
  simp only [report, check, decide_eq_true_eq]
  split
  · rename_i h
    have : g.order ≠ (visits source).map Visit.label := by
      intro eq
      exact (Option.some_ne_none _ <| h.symm.trans (first_none.mpr eq))
    simp [Ne.symm this]
  · rename_i h
    rw [first_none.mp h]
    split <;> simp_all
end Passage.Trial
