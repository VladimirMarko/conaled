import Direct
import Five

namespace FivePoint
open SquareKit SquareKit.FiniteTheory SquareKit.FiniteTheory.Translation FirstOrderCompiler AuthorText

def unchanged : MapOf [s] [s] :=
  extend s (.prim (.call s (by simp)) (.pair (.fst (.var .here)) (.snd (.var .here)))) empty
def altered : Model 4 :=
  [("p1",[0,4,3,2,1,1,0,4,3,2,2,1,0,4,3,3,2,1,0,4,4,3,2,1,1])]
def job : Job :=
  ⟨[s],[s],[t],"sample",source,unchanged,flip,4,[("altered",altered),("expected",table)]⟩
def tokens : List Row :=
  [["op","p0","2"],
   ["program","sample"],
   ["return","p0:x:v"],
   ["middle"],
   ["op","p0","2"],
   ["image","p0","x","y"],
   ["return","p0:x:y"],
   ["target"],
   ["op","p1","2"],
   ["image","p0","x","y"],
   ["return","p1:y:x"],
   ["size","5"],
   ["model","expected"],
   ["p1","0","4","3","2","1","1","0","4","3","2","2","1","0","4","3","3","2","1","0","4","4","3","2","1","0"],
   ["model","altered"],
   ["p1","0","4","3","2","1","1","0","4","3","2","2","1","0","4","3","3","2","1","0","4","4","3","2","1","1"]]

theorem tokenized : rows (include_str "five.maps") = tokens := by decide +kernel

theorem parsed : read tokens = .ok job := by rfl

theorem parse : read (rows (include_str "five.maps")) = .ok job :=
  (congrArg read tokenized).trans parsed

theorem same_assignment : user_fs = assignment := by
  funext a
  obtain ⟨u,h⟩ := a
  obtain rfl := List.mem_singleton.mp h
  rfl

theorem same_table : user_model = table := rfl
theorem same_image : @user_arrow = @flip := rfl
theorem same_program : user_translated = translated := rfl

example : Author.imageAt [s] [t] user_arrow s (by simp) = body := user_exactImage

theorem compiled (x y : Value 4) :
    user_result x y = y - x ∧ run table job.translated x y = y - x := by
  refine ⟨correct x y,?_⟩
  rw [run_eq]
  exact user_every (y,x)

example : run altered job.translated 1 1 = 0 ∧ run altered job.translated 0 1 = 1 ∧
    run altered job.translated 4 4 ≠ user_result 4 4 :=
  ⟨rfl,rfl,(by decide : (1 : Value 4) ≠ 0)⟩

end FivePoint
