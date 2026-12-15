import Frontier
open Lean

namespace Joint

/-- Only the expression inside an annotation is observed. -/
def strip : Expr → Expr
  | .mdata _ x => strip x
  | .app f x => .app (strip f) (strip x)
  | .forallE n a b k => .forallE n (strip a) (strip b) k
  | .lam n a b k => .lam n (strip a) (strip b) k
  | .letE n a b c k => .letE n (strip a) (strip b) (strip c) k
  | .proj n i x => .proj n i (strip x)
  | x => x

def project : ConstantInfo → ConstantInfo
  | .defnInfo d => .defnInfo { d with type := strip d.type, value := strip d.value }
  | .thmInfo d => .thmInfo { d with type := strip d.type, value := strip d.value }
  | c => c

theorem nested (d e : MData) (n : Name) (us : List Level) :
    strip (.mdata d (.mdata e (.const n us))) = .const n us ∧
    Frontier.uses (strip (.mdata d (.mdata e (.const n us)))) = [n] :=
  ⟨rfl, rfl⟩

theorem erase_loss (d : MData) (x : Expr) :
    Expr.mdata d x ≠ x ∧ strip (.mdata d x) = strip x := by
  refine ⟨?_, rfl⟩
  intro eq
  have h := congrArg sizeOf eq
  simp at h
end Joint
