import SquareKit.DependentContextualSemantics
import Examples.NativeBit

/-! Realize projection types as predicates on finite trees. Predicates
and values share a carrier so the raw evaluator can interpret any expression. -/
namespace SquareKit.NativeBit.Semantics
open DependentTheoryMaps DependentPairPresentations DependentPairJudgments Contextual
open Algebra (push)

inductive Value where
  | number (n : Nat)
  | bit (b : Bool)
  | pair (a b : Value)

abbrev D := Value ⊕ (Value → Prop)
abbrev val : Value → D := Sum.inl
abbrev ty : (Value → Prop) → D := Sum.inr

def IsType : D → Prop
  | .inr _ => True
  | _ => False

def Has : D → D → Prop
  | .inl x, .inr p => p x
  | _, _ => False

def unbox : D → Value
  | .inl x => x
  | _ => .number 0

theorem out {x A : D} (h : Has x A) : val (unbox x) = x := by
  cases x with
  | inl => rfl
  | inr => cases A <;> contradiction

def num : D → Nat
  | .inl (.number n) => n
  | _ => 0

def natural := ty fun v => v = .number (num (val v))

/-- Numeric fibers with a specified member at each image of the index operation s. -/
structure Family where
  Accepts : Nat → Nat → Prop
  step : Nat → Nat
  other : Nat → Nat
  next : Nat → Nat
  member : ∀ m, Accepts (step m) (next m)

def Family.fiber (F : Family) (n : D) := ty fun v =>
  v = .number (num (val v)) ∧ F.Accepts (num n) (num (val v))

def product (A : D) (B : D → D) := ty fun
  | .pair x y => Has (val x) A ∧ Has (val y) (B (val x))
  | _ => False

def mk (x y : D) := val (.pair (unbox x) (unbox y))

def first : D → D
  | .inl (.pair x _) => val x
  | _ => val (.number 0)

def second : D → D
  | .inl (.pair _ y) => val y
  | _ => val (.number 0)

theorem parts {p A : D} {B : D → D} (h : Has p (product A B)) :
    Has (first p) A ∧ Has (second p) (B (first p)) := by
  cases p with
  | inl v => cases v <;> first | exact h | contradiction
  | inr => contradiction

variable (F : Family)

def declaration : (sym : Declaration) →
    ((i : Fin sym.bindings.length) → (Fin (sym.bindings.get i) → D) → D) → D
  | .N, _ => natural
  | .B, a => F.fiber (a 0 Fin.elim0)
  | .C, _ => ty (· = .number 0)
  | .s, a => val (.number (F.step (num (a 0 Fin.elim0))))
  | .d, a => val (.number (F.other (num (a 0 Fin.elim0))))
  | .t, a => val (.number (F.next (num (a 0 Fin.elim0))))
  | .u, _ => val (.number 0)

def op : (s : ProjectionSymbol) →
    ((i : Fin s.bindings.length) → (Fin (s.bindings.get i) → D) → D) → D
  | .P, a => product (a 0 Fin.elim0) (fun x => a 1 (fun _ => x))
  | .pair, a => mk (a 2 Fin.elim0) (a 3 Fin.elim0)
  | .fst, a => first (a 2 Fin.elim0)
  | .snd, a => second (a 2 Fin.elim0)
  | .declaration sym, a => declaration F sym a

def prior : Algebra projectionSignature D := ⟨op F, IsType, Has⟩

open Projection
variable {V : Type} (ρ : V → D)

theorem eval_zero (t : PExpr V) :
    (prior F).eval (Sum.elim Fin.elim0 ρ) (zero t) = (prior F).eval ρ t :=
  (prior F).rename _ _ _

theorem eval_P (A : PExpr V) (B : PExpr (Fin 1 ⊕ V)) :
    (prior F).eval ρ (P A B) = product ((prior F).eval ρ A)
      (fun x => (prior F).eval (push ρ x) B) := by
  exact congrArg (fun a => product a (fun x => (prior F).eval (push ρ x) B)) (eval_zero F ρ A)

theorem eval_pair (A : PExpr V) (B : PExpr (Fin 1 ⊕ V)) (a b : PExpr V) :
    (prior F).eval ρ (Projection.pair A B a b) =
      mk ((prior F).eval ρ a) ((prior F).eval ρ b) :=
  congrArg₂ mk (eval_zero F ρ a) (eval_zero F ρ b)

theorem eval_fst (A : PExpr V) (B : PExpr (Fin 1 ⊕ V)) (p : PExpr V) :
    (prior F).eval ρ (Projection.fst A B p) = first ((prior F).eval ρ p) :=
  congrArg first (eval_zero F ρ p)

theorem eval_snd (A : PExpr V) (B : PExpr (Fin 1 ⊕ V)) (p : PExpr V) :
    (prior F).eval ρ (Projection.snd A B p) = second ((prior F).eval ρ p) :=
  congrArg second (eval_zero F ρ p)

theorem product_mk {x y A : D} {B : D → D} (h : Has x A) (k : Has y (B x)) :
    Has (mk x y) (product A B) := by
  change Has (val (unbox x)) A ∧ Has (val (unbox y)) (B (val (unbox x)))
  rw [out h, out k]
  exact ⟨h, k⟩

/-- Family equality on admissible inputs suffices even though raw evaluation
is total. On other inputs the product rejects the first component. -/
theorem product_eq {A A' : D} {B B' : D → D} (h : A = A')
    (k : ∀ x, Has x A → B x = B' x) : product A B = product A' B' := by
  subst A'
  unfold product
  congr 1
  funext v
  cases v with
  | pair a b =>
    change (Has (val a) A ∧ Has (val b) (B (val a))) =
      (Has (val a) A ∧ Has (val b) (B' (val a)))
    by_cases p : Has (val a) A
    · rw [k _ p]
    · simp only [p, false_and]
  | _ => rfl

end SquareKit.NativeBit.Semantics
