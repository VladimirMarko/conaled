import AuthorFile_Pair
import AuthorFile_Alarm

open SquareKit.Author Projects

/-- The installed entry itself has the ordinary word and stack semantics. -/
theorem pair_contract (x y : Word) :
    P_Pair.entry_words.execute (x,y) =
      (((x ++ y) ++ x) ++ (x ++ y),pushTail [true,true]) :=
  P_Pair.entry_words.correct (x,y)

/-- Running the detailed model agrees with running directly on alarms. -/
theorem sensor_contract (i : Fin 4) :
    P_Alarm.entry_sensor.execute i = ProjectReadings.coarse (fun _ => i) :=
  P_Alarm.entry_sensor.correct i

private theorem alarm_table :
    [0,1,2,3].map P_Alarm.entry_sensor.execute = [0,0,0,1] := by decide
