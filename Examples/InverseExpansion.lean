import Examples.MissingInverse
import SquareKit.FirstOrderRelative

/-! No inverse operation expands the free monoid on one generator,
despite stability under every homomorphism of expandable monoids. -/
namespace MissingInverse
open FirstOrderCompiler FirstOrderCompiler.Representation FinitePower

inductive Rule where
  | left
  | right
  | assoc

def times {Γ} (x y : Term Symbol Γ .base) := Term.prim .join (.pair x y)

def laws : Rule → Equation Symbol
  | .left =>
    let x : Term Symbol [.base] .base := .var .here
    Equation.equate (times (.prim .point .unit) x) x
  | .right =>
    let x : Term Symbol [.base] .base := .var .here
    Equation.equate (times x (.prim .point .unit)) x
  | .assoc =>
    let x : Term Symbol [.base, .base, .base] .base := .var (.there (.there .here))
    let y : Term Symbol [.base, .base, .base] .base := .var (.there .here)
    let z : Term Symbol [.base, .base, .base] .base := .var .here
    Equation.equate (times (times x y) z) (times x (times y z))

abbrev Model := Equation.Model laws

def product (M : Model) (x y : M.carrier) := M.meaning .join (x, y)
def unit (M : Model) := M.meaning .point ()

@[instance_reducible] def monoid (M : Model) : Monoid M.carrier where
  mul := product M
  one := unit M
  mul_assoc a b c := M.valid .assoc ((((), a), b), c)
  one_mul a := M.valid .left ((), a)
  mul_one a := M.valid .right ((), a)

def Expansion (M : Model) := { f : M.carrier → M.carrier // @Valid M.carrier (monoid M) f }

def invert : Relative.Request Expansion .base .base := fun _ u => u.val

theorem stable : Relative.Stable invert := by
  intro M N u v f h x
  let _ := monoid N
  change f (u.val x) = v.val (f x)
  apply left_inv_eq_right_inv _ (v.property.2 (f x))
  have e : f (product M (u.val x) x) = f (u.val x) * f x := h .join (u.val x, x)
  exact e.symm.trans ((congrArg f (u.property.1 x)).trans (h .point ()))

def reduct (G : Type) [Monoid G] : Model where
  carrier := G
  meaning := ops
  valid r := by
    cases r
    · exact fun v => one_mul v.2
    · exact fun v => mul_one v.2
    · exact fun v => mul_assoc v.1.1.2 v.1.2 v.2

theorem no_free_expansion : ¬Nonempty (Expansion (Relative.model laws [.base])) := by
  intro e
  obtain ⟨t, h⟩ := (Relative.on_expansions invert e).mp stable
  apply no_finite_term
  refine ⟨t, fun G _ _ x => ?_⟩
  let u : Expansion (reduct G) := ⟨Inv.inv (α := G), ⟨fun (a : G) => inv_mul_cancel a, fun (a : G) => mul_inv_cancel a⟩⟩
  exact congrFun (h (reduct G) u) x
end MissingInverse
