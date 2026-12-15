import Starter

namespace Echo

def execute (x : String) := x
def expected (x y : String) := Starter.Equal String x y
theorem checked (x : String) : expected x (execute x) := Starter.same String x
def entry : AuthorProject.Entry String String :=
  ⟨execute,expected,checked,AuthorProject.parseOne,AuthorProject.showOne⟩

end Echo
