import Examples.AssignmentReader

/-! Subtraction modulo three distinguishes the coordinates. The extra row remains unread. -/

namespace SquareKit.FiniteTheory.AssignmentChecks

def sub : Symbol := ⟨"d",.binary⟩
def sig : Vocabulary := [⟨"z",.nullary⟩,⟨"u",.unary⟩,sub]
def ops : List Row := [["op","z","0"],["op","u","1"],["op","d","2"]]
def dataRows : List Row :=
  [["z","2"],["u","1","2","0"],["d","0","2","1","1","0","2","2","1","0"]]
def table : Model 2 := [("z",[2]),("u",[1,2,0]),("d",[0,2,1,1,0,2,2,1,0])]
def suffix : List Row := [["z","0"]]

theorem vocabulary : readOps [] (ops ++ dataRows ++ suffix) = .ok (sig,dataRows ++ suffix) := by
  rfl

theorem accepted : readModel 2 sig (dataRows ++ suffix) = .ok (table,suffix) := by
  rfl

theorem unique : UniqueNames sig := read_unique (by simp [UniqueNames]) vocabulary

example : Assignment.encode (Assignment.readBack table : Assignment sig 2) = table :=
  read_roundtrip vocabulary accepted

example (f : Assignment sig 2) : Assignment.readBack (Assignment.encode f) = f :=
  Assignment.read_encode unique f

example : (Assignment.equiv unique (Assignment.readBack table : Assignment sig 2)).val = table :=
  Assignment.encode_read unique table (read_complete accepted).1

example : ∃ es token, ("d" :: es) ∈ (dataRows ++ suffix).take sig.length ∧
    es[1]? = some token ∧ number token = .ok 2 :=
  read_cell unique accepted sub (by simp [sig]) ((0,1) : Value 2 × Value 2)

example : applyTable table sub ((1,0) : Value 2 × Value 2) = 1 := rfl
example : applyTable table ⟨"z",.nullary⟩ () = 2 := rfl
example : applyTable table ⟨"u",.unary⟩ (2 : Value 2) = 0 := rfl

def z : Symbol := ⟨"z",.nullary⟩
def shadow : Model 2 := [("z",[0]),("z",[1])]
example : Complete [z,z] shadow := rfl
example : Assignment.encode (Assignment.readBack shadow : Assignment [z,z] 2) ≠ shadow := by
  decide +kernel
example : (readOps [] [["op","z","0"],["op","z","0"]]).isOk = false := rfl

def sparse : Model 2 := [("z",[])]
example : applyTable sparse z () = 0 := rfl
example : Assignment.encode (Assignment.readBack sparse : Assignment [z] 2) ≠ sparse := by
  decide +kernel
example : (readModel 2 [z] [["z"]]).isOk = false := rfl
example : (readModel 2 [z] [["z","3"]]).isOk = false := rfl
example : (readModel 2 [z] []).isOk = false := rfl
example : (readModel 2 sig dataRows.reverse).isOk = false := rfl

end SquareKit.FiniteTheory.AssignmentChecks
