import WordCommand
import Installed

set_option autoImplicit false
set_option warningAsError true

namespace WordCommand
open AuthorProject SquareKit.Author Projects

def spelling : Word → String
  | [] => "-"
  | b :: bs => String.ofList ((b :: bs).map fun bit => if bit then '1' else '0')

def words : Protocol Input where
  decode := grammar
  answer w :=
    let xy := w.1 ++ w.2
    "result " ++ spelling ((xy ++ w.1) ++ xy) ++ "\nsaved " ++ "11"

theorem pair_checked : Boundary words P_Pair.entry_words where
  parse := parsed
  render w z h := by
    change z = (((w.1 ++ w.2) ++ w.1) ++ (w.1 ++ w.2),pushTail [true,true]) at h
    subst z
    have spec (v : Word) : ScopedWords.display v = spelling v := by cases v <;> rfl
    change ScopedWords.displayResult _ = _
    simp [ScopedWords.displayResult, spec, words, pushTail, spelling]
    rfl

def alarm : Protocol ProjectReadings.Detail where
  decode
    | [s] => if s = "0" then .ok 0 else if s = "1" then .ok 1 else
               if s = "2" then .ok 2 else if s = "3" then .ok 3 else
                 .error "expected one reading from 0 to 3"
    | _ => .error "expected one reading from 0 to 3"
  answer x := if x = 3 then "1" else "0"

theorem alarm_checked : Boundary alarm P_Alarm.entry_sensor where
  parse args := by
    match args with
    | [] => rfl
    | s :: t :: rest =>
      change ProjectReadings.parse _ = _
      simp [ProjectReadings.parse,alarm]
    | [s] =>
      change ProjectReadings.parse [s] = _
      simp [ProjectReadings.parse, alarm]
      split <;> simp_all
  render i a h := by
    change a = ProjectReadings.coarse (fun _ => i) at h
    subst a
    exact (show ∀ x : Fin 4, ProjectReadings.display (ProjectReadings.coarse (fun _ => x)) =
      alarm.answer x by decide) i

theorem pair_command (args : List String) :
    P_Pair.entry_words.observe args = words.expected args := pair_checked.correct args

theorem sensor_command (args : List String) :
    P_Alarm.entry_sensor.observe args = alarm.expected args := alarm_checked.correct args

private theorem empty_words :
    P_Pair.entry_words.observe ["-","-"] = ⟨0,"result -\nsaved 11\n",""⟩ :=
  pair_checked.accepts (x := ([],[])) rfl

private theorem trailing :
    ordinary.observe ["1","0","extra"] = ⟨1,"","expected two bit words\n"⟩ :=
  ordinary_checked.rejects (why := "expected two bit words") rfl

end WordCommand
