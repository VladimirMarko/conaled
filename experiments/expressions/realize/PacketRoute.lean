import Orders
import Wiring

set_option autoImplicit false
set_option warningAsError true
namespace Realize
open Segment Promises

def Tagged (i : Packet) : Prop := i.y.length = 1 ∧ i.z.length = 1

/-- A reader may exchange the meanings of the tag inputs. -/
def input (turn : Bool) (i : Packet) :=
  if turn then {i with y := i.z, z := i.y} else i

def directWord (turn : Bool) (i : Packet) :=
  let j := input turn i
  j.z ++ (j.x ++ j.y)

theorem reader (turn : Bool) (i : Packet) (w : Word) :
    Fields (input turn i) w ↔ w = directWord turn i :=
  fields_iff ..

theorem size_eq (turn : Bool) (i : Packet) (h : Tagged i) :
    (directWord turn i).length = i.x.length + 2 := by
  cases turn <;> simp [directWord,input,h.1,h.2] <;> omega

theorem collapsed_input (turn : Bool) :
    ¬∃ f : Nat → Word, ∀ i, Tagged i → Fields (input turn i) (f i.x.length) := by
  rintro ⟨f,h⟩
  have a := (reader ..).mp (h ⟨[false],[true],[false]⟩ ⟨rfl,rfl⟩)
  have b := (reader ..).mp (h ⟨[true],[true],[false]⟩ ⟨rfl,rfl⟩)
  have bad := a.symm.trans b
  cases turn <;> contradiction

/-- A simultaneous substitution for three word variables in the packet context. -/
def plug (body x y z : Expr) := body.fold Expr.app x y z

theorem splice (body x y z : Expr) (i : Packet) :
    run (plug body x y z) i = run body ⟨run x i, run y i, run z i⟩ := by
  unfold run plug Expr.word
  induction body with
  | app l r hl hr => simp only [Expr.fold,hl,hr]
  | _ => rfl

/-- Read an explicitly wired tree in the provider's operand convention. -/
def decode (k : Provider) (e : Expr) : Expr :=
  e.fold (fun l r => let p := k.order.wire l r; .app p.1 p.2) .a .b .c

theorem physical (k : Provider) (e : Expr) (s : Word) (a b c : Summary s) :
    e.fold (k.op s) a b c = (decode k e).summary s a b c := by
  unfold decode Expr.summary
  induction e with
  | app l r hl hr =>
    rw [Expr.fold,hl,hr]
    have h := k.adapt s
    cases o : k.order <;> simp only [o,Order.wire,Expr.fold] at h ⊢
    · exact h _ _
    · exact h _ _
  | _ => rfl

def keys (e : Expr) := Wiring.ports e 0 1 2
def goal (turn : Bool) : List Nat := if turn then [1,0,2] else [2,0,1]

private def field (i : Packet) (j : Nat) := match j with
  | 0 => i.x
  | 1 => i.y
  | _ => i.z

theorem expand (e : Expr) (i : Packet) :
    run e i = (keys e).flatMap (field i) := by
  unfold run keys Wiring.ports Expr.word
  induction e with
  | app l r hl hr => simp only [Expr.fold,hl,hr,List.flatMap_append]
  | _ => simp [Expr.fold,field]

theorem realizes {k : Provider} {e : Expr} {turn : Bool}
    (h : keys (decode k e) = goal turn) (i : Packet) :
    Fields (input turn i) (run (decode k e) i) := by
  rw [reader,expand,h]
  cases turn <;> simp [goal,field,directWord,input]

end Realize
