import AcrossStyle

namespace Style
open Edit

def exampleEdit := Edit.seq (.locally (.seq (.chooseStyle true) .stamp)) .stamp

def nested := Edit.seq (.locally (.seq (.chooseStyle true)
  (.seq (.locally (.seq (.chooseStyle false) .stamp)) .stamp))) .stamp

theorem visible (p : Edit) (d : Doc) : printedAt p d = see p d := by
  rw [printedAt,complete]
  rfl

theorem nested_exact (d : Doc) : printedAt nested d = ((d.1 ++ [false]) ++ [true]) ++ [d.2] := by
  rw [visible]
  rfl

theorem example_exact (d : Doc) : printedAt exampleEdit d = (d.1 ++ [true]) ++ [d.2] := by
  rw [visible]
  rfl

theorem misleading (d : Doc) : printedAt (erase exampleEdit) d = printedAt exampleEdit d ↔
    d.2 = true := by
  rw [example_exact,visible]
  change (d.1 ++ [true]) ++ [true] = _ ↔ _
  exact ⟨fun h => (List.singleton_inj.mp (List.append_cancel_left h)).symm,
    fun h => congrArg (fun b => (d.1 ++ [true]) ++ [b]) h.symm⟩

theorem restore_law (p : Edit) (b : Bool) :
    run (.seq (.locally p) (.chooseStyle b)) = run (.seq p (.chooseStyle b)) := rfl

theorem raw_law (p : Edit) (b : Bool) :
    store 0 (.seq (.locally p) (.chooseStyle b)) = store 0 (.seq p (.chooseStyle b)) := rfl

theorem extra (p : Edit) (b : Bool) (r : Stored) :
    decode (store 1 (.seq (.locally p) (.chooseStyle b)) r) =
      decode (store 1 (.seq p (.chooseStyle b)) r) ∧
    store 1 (.seq (.locally p) (.chooseStyle b)) r ≠ store 1 (.seq p (.chooseStyle b)) r := by
  refine ⟨rfl,fun h => ?_⟩
  exact Nat.succ_ne_self _ (congrArg (fun s : Stored => s.2.2) h)

theorem leak (p : Edit) (d : Doc) :
    (∀ q, see q (run (.locally p) d) = see q (run p d)) ↔ d.2 = (run p d).2 := by
  rw [suffixes]
  exact ⟨congrArg Prod.snd,fun h => Prod.ext rfl h⟩

example (p : Edit) (d : Doc) : see (.locally p) d = see p d := rfl

example : see (.locally (.seq (.chooseStyle true) .stamp)) ([],false) ≠
    see (.seq (.locally (.chooseStyle true)) (.locally .stamp)) ([],false) := by decide

#eval printedAt nested ([],false)
#eval shownAt nested ([],false,5)
#eval printedAt (erase nested) ([],false)

end Style
