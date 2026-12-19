import Init

/-! A crisp path motive with first endpoint box x. Endpoint bodies
under x,y,p specialize to box x on the diagonal. Datum bodies under
x are loops there. The two sorts have separate variables. -/
set_option autoImplicit false
set_option warningAsError true
namespace SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
universe v

inductive Endpoint (I : Type v) where
  | var (i : I)
  | first
  | second

inductive Loop (J : Type v) where
  | var (j : J)
  | refl

structure Input (I J : Type v) where
  endpoint : Endpoint I
  datum : Loop J

structure Assignment (I J K L : Type v) where
  points : I → Endpoint K
  loops : J → Loop L

variable {I J K L M T : Type v}
    (f : Assignment I J K L) (g : Assignment K L M T)

def Endpoint.subst : Endpoint I → Endpoint K
  | .var i => f.points i
  | .first => .first
  | .second => .second

def Loop.subst : Loop J → Loop L
  | .var j => f.loops j
  | .refl => .refl

def Input.subst (a : Input I J) : Input K L :=
  ⟨a.endpoint.subst f, a.datum.subst f⟩

def identity (I J : Type v) : Assignment I J I J := ⟨.var, .var⟩
def Assignment.paste : Assignment I J M T :=
  ⟨fun i => (f.points i).subst g, fun j => (f.loops j).subst g⟩

theorem Input.unit (a : Input I J) : a.subst (identity I J) = a := by
  rcases a with ⟨a, b⟩
  cases a <;> cases b <;> rfl

theorem Input.paste (a : Input I J) :
    (a.subst f).subst g = a.subst (f.paste g) := by
  rcases a with ⟨a, b⟩
  cases a <;> cases b <;> rfl

def boxPath (I J : Type v) : Input I J := ⟨.second, .refl⟩

end SquareKit.Cubical.SmoothModes.Crisp.Syntax.BoxInput
