import Labels
import LiftRecipe

namespace Capability
open FirstOrderCompiler FirstOrderCompiler.Equation Supply

def key {S : Type} {n : S → Nat} : Prim n a b → Option (Option S)
  | .join => none
  | .body => some none
  | .call i => some (some i)

theorem key_inj {S : Type} {n : S → Nat} (x : Prim n a b) (y : Prim n c d)
    (h : key x = key y) : HEq x y := by
  cases x <;> cases y <;> simp [key] at h ⊢
  subst_vars
  rfl

instance {S : Type} [DecidableEq S] {n : S → Nat} : DecidableEq (Prim n a b) :=
  fun x y => if h : key x = key y then isTrue (eq_of_heq (key_inj x y h))
  else isFalse fun e => h (congrArg key e)
end Capability

namespace FirstOrderCompiler.Supply
open Equation
variable {I : Type} {P : Ty → Ty → Type} (A : I → Equation P)

def under (body : Term P (a :: Γ) b) (e : Equation P) : List (Label A) :=
  match e with
  | ⟨Δ,c,x,y⟩ =>
    if h : Δ = Γ then
      if k : c = a then
        [entry A (.use (k ▸ h ▸ x) (k ▸ h ▸ y) body)]
      else []
    else []

def focus (ks : List I) (t : Pool P) (body : Term P (a :: Γ) b) : List (Label A) :=
  let seeds := ks.map fun k => entry A (.law k)
  let instances := ks.flatMap fun k =>
    let e := A k
    (substitutions t Γ e.ctx).map fun s => entry A (.inst e.lhs e.rhs s)
  let all := seeds ++ instances
  all ++ all.flatMap fun r => under A body r.result

end FirstOrderCompiler.Supply
