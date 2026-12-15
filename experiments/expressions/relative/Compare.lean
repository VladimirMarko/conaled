import Normalize
import SquareKit.FirstOrderRelative

namespace Capability
open AuthorText SquareKit.Author FirstOrderCompiler FirstOrderCompiler.Representation.Relative

abbrev P := Prim user_profile

def joinTerm {Γ} (x y : Term P Γ .base) : Term P Γ .base := .prim .join (.pair x y)

def equations : Bool → Equation P
  | false =>
    let x : Term P [.base] .base := .var .here
    Equation.equate (joinTerm x (.prim (.call red) .unit)) x
  | true =>
    let x : Term P [.base, .base, .base] .base := .var (.there (.there .here))
    let y : Term P [.base, .base, .base] .base := .var (.there .here)
    let z : Term P [.base, .base, .base] .base := .var .here
    Equation.equate (joinTerm (joinTerm x y) z) (joinTerm x (joinTerm y z))

abbrev M := Equation.Model equations

def mul (m : M) (x y : m.carrier) := m.meaning .join (x, y)

def provider (m : M) : Ops user_profile m.carrier :=
  fun i v => m.meaning (.call i) (Capability.pack _ v)

theorem assoc (m : M) (x y z : m.carrier) :
    mul m (mul m x y) z = mul m x (mul m y z) :=
  m.valid true ((((), x), y), z)

theorem right (m : M) (x : m.carrier) :
    mul m x (provider m red Fin.elim0) = x :=
  m.valid false ((), x)

def demand : Demand equations .base .base :=
  fun m x => requestTri _ (mul m) (provider m) (assoc m) (right m) x (m.meaning .body)

theorem manual : denote equations tri = demand := by
  funext m x
  exact realize_tri (mul m) (provider m) (assoc m) (right m) x (m.meaning .body)

theorem automatic : denote equations (extract requestTri) = demand := by
  funext m x
  exact realizes (mul m) (provider m) x (m.meaning .body) requestTri natural_requestTri (assoc m) (right m)

theorem one_class :
    Representation.Relative.pack (agreement equations [.base]) .base (Representation.expose tri) =
    Representation.Relative.pack (agreement equations [.base]) .base (Representation.expose (extract requestTri)) := by
  have h : Uniform demand := (representable _).mpr ⟨tri, manual⟩
  exact ((class_eq demand h _).mpr manual).trans ((class_eq demand h _).mpr automatic).symm

#print axioms one_class
end Capability
