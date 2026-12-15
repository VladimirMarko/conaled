import Installation
import Repeated
namespace NamedTrial
open ScopedFamily Installed AuthorText

def inputs : Slot 0 → Nat := fun (x : Bool) => if x then 3 else 1
def recipe := IterationCost.repeated 2

def Fits : (n : Nat) → (Slot n → Nat) → Prop
  | 0, u => u = inputs
  | n+1, u => Fits n (fun i => u (some i))

def Result : Nat → Type
  | 0 => Nat
  | n+1 => (Slot (n+1) → Nat) → Nat

def store : (n : Nat) → ((Slot n → Nat) → Nat) → Result n
  | 0, f => f inputs
  | _+1, f => f

def runAt : {n : Nat} → Result n → (Slot n → Nat) → Nat
  | 0, x, _ => x
  | _+1, f, u => f u

theorem run_store (n : Nat) (f : (Slot n → Nat) → Nat) (u : Slot n → Nat) (h : Fits n u) :
    runAt (store n f) u = f u := by
  cases n with
  | zero => exact congrArg f (Eq.symm h)
  | succ => rfl

structure Link (n : Nat) (e : user_Expr (Vars n)) where
  tree : Tree n
  matchesSource : e = encode tree
  result : Result n
  sound : ∀ u, Fits n u → runAt result u = tree.read recipe Nat.add u

variable {n : Nat} {x y : user_Expr (Vars n)} {b : user_Expr (Vars (n+1))}

def link (tree : Tree n) (h : x = encode tree) (f : (Slot n → Nat) → Nat)
    (law : ∀ u, Fits n u → f u = tree.read recipe Nat.add u) : Link n x :=
  ⟨tree,h,store n f,fun u i => (run_store n f u i).trans (law u i)⟩

def input (i : Bool) : Link 0 (user_ref Bool i) :=
  link (.input i) rfl (fun u => u i) (fun _ _ => rfl)

def here (n : Nat) : Link (n+1) (user_here (Vars n)) :=
  link .here rfl (fun u => u none) (fun _ _ => rfl)

def outer (v : Link n x) : Link (n+1) (user_outer (Vars n) x) :=
  link (.outer v.tree) (congrArg (user_outer _) v.matchesSource)
    (fun u => runAt v.result (fun i => u (some i)))
    (fun _ h => v.sound _ h)

def cat (v : Link n x) (w : Link n y) : Link n (user_cat (Vars n) x y) :=
  link (.cat v.tree w.tree) (congrArg₂ (user_cat _) v.matchesSource w.matchesSource)
    (fun u => runAt v.result u + runAt w.result u)
    (fun u h => congrArg₂ Nat.add (v.sound u h) (w.sound u h))

def bind (v : Link n x) (w : Link (n+1) b) : Link n (user_local (Vars n) x b) :=
  link (.bind v.tree w.tree) (congrArg₂ (user_local _) v.matchesSource w.matchesSource)
    (fun u => recipe.eval Nat.add (runAt v.result u) (fun a => runAt w.result (extend u a)))
    (fun u h => congrArg₂ (recipe.eval Nat.add) (v.sound u h)
      (funext fun a => w.sound (extend u a) h))
end NamedTrial
