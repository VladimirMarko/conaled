import Controls
import SquareKit.GuardedTheory.OperationRelation

namespace EditExtension
open SquareKit.GuardedTheory DocumentEdit

inductive Old where
  | skip
  | add (i : Field) (b : Bool)
  | copy (i : Field)
  | seq
  | scoped

def arity : Old → Nat
  | .seq => 2
  | .scoped => 1
  | _ => 0

def basic : Signature := ⟨Old, arity, Empty, Empty.elim⟩
def more : Signature := ⟨Unit, fun _ => 2, Empty, Empty.elim⟩
abbrev full := basic.sum more

abbrev Base := Term basic Empty
abbrev Program := Term full Empty
abbrev Arr (A : Type) := Page A → Page A

def pair {A : Type} (x y : A) : Fin 2 → A := fun i => if i.val = 0 then x else y

def encode : Edit → Base
  | .skip => .app Old.skip Fin.elim0
  | .add i b => .app (Old.add i b) Fin.elim0
  | .copy i => .app (Old.copy i) Fin.elim0
  | .seq p q => .app Old.seq (pair (encode p) (encode q))
  | .scoped p => .app Old.scoped (fun _ => encode p)

def reconstruct : (o : Old) → (Fin (arity o) → Edit) → Edit
  | .skip, _ => .skip
  | .add i b, _ => .add i b
  | .copy i, _ => .copy i
  | .seq, xs => .seq (xs (0 : Fin 2)) (xs (1 : Fin 2))
  | .scoped, xs => .scoped (xs (0 : Fin 1))

def extend (A : Type) (f : (o : Old) → (Fin (arity o) → A) → A)
    (g : A → A → A) : Algebra full where
  Carrier := A
  operation
    | .inl o, xs => f o xs
    | .inr _, xs => g (xs (0 : Fin 2)) (xs (1 : Fin 2))
  Predicate
    | .inl p => nomatch p
    | .inr p => nomatch p

def inc (p : Edit) : Program := (encode p).inl more

def project (p : Program) : Edit :=
  p.eval (extend Edit reconstruct Edit.seq) Empty.elim

theorem original (p : Edit) : project (inc p) = p := by
  induction p with
  | skip | add _ _ | copy _ => rfl
  | seq p q ih jh => exact congrArg₂ Edit.seq ih jh
  | «scoped» p ih => exact congrArg Edit.scoped ih

theorem injective : Function.Injective inc := Function.LeftInverse.injective original

def splice (p q : Program) : Program := .app (.inr ()) (pair p q)
def sequence (p q : Program) : Program := .app (.inl Old.seq) (pair p q)
def localize (p : Program) : Program := .app (.inl Old.scoped) (fun _ => p)

end EditExtension
