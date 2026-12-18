import InstalledCommand
import Lean

set_option autoImplicit false
set_option warningAsError true

namespace WordCommand
open AuthorProject SquareKit.Author Projects

variable {B : Type}

def swapped (e : Entry Input B) : Entry Input B :=
  { e with parse := fun args => e.parse args.reverse }

def stale (e : Entry Input B) : Entry Input B :=
  { e with display := fun _ => e.display (e.execute ([],[])) }

/-- An alternative entry with its own input convention and specification. -/
def other (e : Entry Input B) : Entry Input B :=
  ⟨e.execute ∘ Prod.swap, fun x => e.spec x.swap, fun x => e.correct x.swap,
   e.parse, e.display⟩

def twice (w : Input) := concatenate w ++ concatenate w
def Repeated (w : Input) (z : Word) : Prop := z = twice w
theorem twice_correct (w : Input) : Repeated w (twice w) := rfl

def alternate : Entry Input Word :=
  ⟨twice,Repeated,twice_correct,ScopedWords.parsePair,preview⟩

theorem alternate_checked : Boundary first alternate where
  parse := parsed
  render w z h := by
    change z = twice w at h
    subst z
    apply Eq.trans _ (preview_eq _)
    change preview (concatenate w ++ concatenate w) = preview (concatenate w)
    cases concatenate w with
    | nil => rfl
    | cons b bs => cases b <;> rfl

theorem indistinguishable (args : List String) :
    alternate.observe args = ordinary.observe args :=
  (alternate_checked.correct args).trans (ordinary_checked.correct args).symm

private theorem different :
    alternate.execute ([false],[]) ≠ ordinary.execute ([false],[]) := by decide

private theorem lossy :
    preview [true] = preview [true,false] ∧ preview [] ≠ preview [true] := by decide

private def Detects (p : Protocol Input) (e : Entry Input B) : Prop :=
  e.observe ["0","1"] ≠ p.expected ["0","1"]

private theorem broken {p : Protocol Input} {e : Entry Input B} (h : Detects p e) :
    ¬ Boundary p e := fun ok => h (ok.correct _)

private theorem compiled :
    ¬ Boundary words (swapped P_Pair.entry_words) ∧
    ¬ Boundary words (stale P_Pair.entry_words) ∧
    ¬ Boundary words (other P_Pair.entry_words) :=
  ⟨broken (by unfold Detects; decide),broken (by unfold Detects; decide),
   broken (by unfold Detects; decide)⟩

private theorem direct :
    ¬ Boundary first (swapped ordinary) ∧ ¬ Boundary first (stale ordinary) ∧
    ¬ Boundary first (other ordinary) :=
  ⟨broken (by unfold Detects; decide),broken (by unfold Detects; decide),
   broken (by unfold Detects; decide)⟩

end WordCommand

open Lean in
/-- Inspect the elaborated launcher without unfolding a selected entry. -/
def WordCommand.links (env : Environment) (root : Name) : Bool :=
  match env.find? `main with
  | some (.defnInfo d) =>
    d.value.getAppFn == mkConst `AuthorProject.run &&
    d.value.getAppNumArgs == 3 && d.value.getAppArgs.back? == some (mkConst root)
  | _ => false
