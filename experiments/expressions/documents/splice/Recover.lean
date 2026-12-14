import Authored
import Stack

/-! Check the polymorphic programs against the independent grammar. -/
namespace EditComparison
open AuthorText DocumentEdit

def field : Bool → Field
  | false => .heading
  | true => .body

def bit : Field → Bool
  | .heading => false
  | .body => true

def recover (p : user_Edit) : Edit :=
  p Edit .skip (fun i => .add (field i)) (fun i => .copy (field i)) .seq .scoped .splice

def encode : Edit → user_Edit
  | .skip => user_skip
  | .add i b => user_add (bit i) b
  | .copy i => user_copy (bit i)
  | .seq p q => user_seq (encode p) (encode q)
  | .scoped p => user_scope (encode p)
  | .splice p q => user_splice (encode p) (encode q)

theorem recover_encode (e : Edit) : recover (encode e) = e := by
  induction e with
  | skip => rfl
  | add i b | copy i => cases i <;> rfl
  | seq p q ih jh => exact congrArg₂ Edit.seq ih jh
  | «scoped» e ih => exact congrArg Edit.scoped ih
  | splice p q ih jh => exact congrArg₂ Edit.splice ih jh

theorem generated (e : Edit) : user_Generated (encode e) := by
  intro P z a c s l j
  induction e with
  | skip => exact z
  | add i b => exact a (bit i) b
  | copy i => exact c (bit i)
  | seq p q ih jh => exact s _ _ ih jh
  | «scoped» e ih => exact l _ ih
  | splice p q ih jh => exact j _ _ ih jh

/-- Equality as polymorphic programs, including at algebras other than these two. -/
theorem uniform {p : user_Edit} (h : user_Generated p) : encode (recover p) = p := by
  refine h (fun e => encode (recover e) = e) rfl ?_ ?_ ?_ ?_ ?_
  · intro i b
    cases i <;> rfl
  · intro i
    cases i <;> rfl
  · intro x y u v
    exact congrArg₂ user_seq u v
  · intro x u
    exact congrArg user_scope u
  · intro x y u v
    exact congrArg₂ user_splice u v

theorem readback (e : Edit) (A : Type) (f : A → Bool → A) :
    user_act A f (encode e) = act f e := by
  induction e with
  | skip => rfl
  | add i b | copy i => cases i <;> rfl
  | seq p q ih jh =>
    change user_act A f (encode q) ∘ user_act A f (encode p) = _
    rw [ih,jh]
    rfl
  | splice p q ih jh =>
    have joined := congrArg₂ (fun f g : Page A → Page A => fun d => ((f d).1,(g d).2)) ih jh
    exact joined
  | «scoped» p ih =>
    change restore (user_act A f (encode p)) = _
    rw [ih]
    rfl

theorem faithful {p : user_Edit} (h : user_Generated p) : user_direct p = run (recover p) :=
  (congrArg user_direct (uniform h)).symm.trans (readback _ Word snoc)

end EditComparison
