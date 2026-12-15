import Extension
import SquareKit.FirstOrderRelative

namespace Capability.Involution
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation.Relative

abbrev Signature := Prim user_profile

def tag {Γ} (x : Term Signature Γ .base) : Term Signature Γ .base :=
  .prim (.call blue) (.pair x .unit)

def theory (_ : Unit) : Equation Signature :=
  let x : R := .var .here
  Equation.equate (tag (tag x)) x

abbrev Model := Equation.Model theory

def join (m : Model) (x y : m.carrier) := m.meaning .join (x, y)

def provider (m : Model) : Ops user_profile m.carrier :=
  fun i v => m.meaning (.call i) (Capability.pack _ v)

theorem valid (m : Model) : user_inverseTag m.carrier (join m) (provider m) :=
  fun x => m.valid () ((), x)

def demand (h : user_TurnRequest) : Demand theory .base .base :=
  fun m x => h _ (join m) (provider m) (valid m) (canonical _ _) x (m.meaning .body)

theorem recovered (h : user_TurnRequest) (law : user_RespectsRules user_inverseTag user_extensional h) :
    denote theory (selected (user_repaired h law)) = demand h := by
  funext m x
  exact (Representation.sound m.meaning _ (uniform (n := user_profile) (user_repair h)
    (user_repairLaw h law)) x).trans
    (user_repairFit h law _ (join m) (provider m) (valid m) (canonical _ _) x (m.meaning .body)).symm

def long : R :=
  let x : R := .var .here
  .prim .body (.prim .join (.pair (tag (tag x)) (tag x)))

theorem written : denote theory long = demand user_askTurn := rfl

private theorem long_ne_selected : long ≠ selected user_recoveredTurn := by intro e; cases e

theorem same_class :
    Representation.Relative.pack (agreement theory [.base]) .base (Representation.expose long) =
    Representation.Relative.pack (agreement theory [.base]) .base
      (Representation.expose (selected user_recoveredTurn)) := by
  have h : Uniform (demand user_askTurn) := (representable _).mpr ⟨long, written⟩
  exact ((class_eq _ h _).mpr written).trans
    ((class_eq _ h _).mpr (recovered user_askTurn user_lawTurn)).symm

end Capability.Involution
