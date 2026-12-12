import Applications.Circuits.Words
import SquareKit.FirstOrderSubstitution

/-! Affine expressions over residues modulo sixteen, compiled to Boolean circuits. -/
namespace Applications.Circuits.Affine
open FirstOrderCompiler Words

abbrev R := BitVec 4

inductive Op : Ty → Ty → Type where
  | lit (k : Int) : Op .unit .base
  | plus : Op (.prod .base .base) .base
  | scale (k : Fin 16) : Op .base .base

def meaning : Op a b → Val R a → Val R b
  | .lit k, _ => BitVec.ofInt 4 k
  | .plus, (x,y) => x + y
  | .scale k, x => BitVec.ofInt 4 k.val * x

def layout : Ty → Ty
  | .unit => .unit
  | .base => shape 4
  | .prod a b => .prod (layout a) (layout b)

def wires : (a : Ty) → Val R a ≃ Val Bool (layout a)
  | .unit => Equiv.refl Unit
  | .base => ⟨encode, decode, decode_encode, encode_decode⟩
  | .prod a b => (wires a).prodCongr (wires b)

def constant : {n : Nat} → Bits n → Circuit .unit (shape n)
  | 0, _ => .terminate
  | _ + 1, (b,t) => .pair (.gate (.constant b)) (constant t)

theorem constant_execute (x : Bits n) : (constant x).execute () = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases x with ⟨b,t⟩
    exact congrArg (Prod.mk b) (ih t)

def times : Nat → Circuit (shape 4) (shape 4)
  | 0 => .compose (constant (encode 0#4)) .terminate
  | n + 1 => .compose (add 4) (.pair (times n) .identity)

theorem times_execute (n : Nat) (x : Bits 4) :
    decode ((times n).execute x) = BitVec.ofNat 4 n * decode x := by
  induction n with
  | zero =>
    change decode ((constant (encode 0#4)).execute ()) = 0#4 * decode x
    rw [constant_execute, decode_encode, BitVec.zero_mul]
  | succ n ih =>
    change decode ((add 4).execute ((times n).execute x, x)) = _
    rw [add_correct, ih, BitVec.ofNat_add, BitVec.add_mul, BitVec.one_mul]

def lower : Op a b → Circuit (layout a) (layout b)
  | .lit k => constant (encode (BitVec.ofInt 4 k))
  | .plus => add 4
  | .scale k => times (BitVec.ofInt 4 k.val).toNat

def target : Target Op where
  Hom a b := Circuit (layout a) (layout b)
  ident := .identity
  comp := .compose
  terminal := .terminate
  fst := .first
  snd := .second
  pair := .pair
  primitive := lower

def sound : Sound R target meaning where
  denote {a b} c x := (wires b).symm (Circuit.execute c (wires a x))
  ident x := Equiv.symm_apply_apply _ x
  comp {a b c} g f x := by
    change (wires c).symm (Circuit.execute g (Circuit.execute f (wires a x))) = _
    rw [Equiv.apply_symm_apply]
  terminal _ := rfl
  fst {a b} x := (wires a).symm_apply_apply x.1
  snd {a b} x := (wires b).symm_apply_apply x.2
  pair _ _ _ := rfl
  primitive p x := by
    cases p with
    | lit k =>
      change decode ((constant (encode (BitVec.ofInt 4 k))).execute ()) = BitVec.ofInt 4 k
      rw [constant_execute, decode_encode]
    | plus =>
      change decode ((add 4).execute (encode x.1, encode x.2)) = x.1 + x.2
      rw [add_correct, decode_encode, decode_encode]
    | scale k =>
      change decode ((times (BitVec.ofInt 4 k.val).toNat).execute (encode x)) = BitVec.ofInt 4 k.val * x
      rw [times_execute, decode_encode, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem execute_compile (t : Term Op Γ a) (ρ : Val R (context Γ)) :
    (wires a).symm (Circuit.execute (compile target t) (wires (context Γ) ρ)) =
      eval meaning t ρ :=
  compile_sound target sound t ρ

theorem execute_subst (t : Term Op Γ a) (s : Term.Sub Op Γ Δ)
    (ρ : Val R (context Γ)) (τ : Val R (context Δ))
    (h : ∀ {b} (v : Var Γ b), eval meaning (s v) τ = lookup v ρ) :
    (wires a).symm (Circuit.execute (compile target (t.subst s)) (wires (context Δ) τ)) =
      eval meaning t ρ :=
  (execute_compile _ _).trans (Term.eval_subst meaning t s ρ τ h)

def integer : Op a b → Val Int a → Val Int b
  | .lit k, _ => k
  | .plus, (x,y) => x + y
  | .scale k, x => (k.val : Int) * x

def reduce : (a : Ty) → Val Int a → Val R a
  | .unit, _ => ()
  | .base, x => BitVec.ofInt 4 x
  | .prod a b, p => (reduce a p.1, reduce b p.2)

theorem reduce_eval (t : Term Op Γ a) (ρ : Val Int (context Γ)) :
    reduce a (eval integer t ρ) = eval meaning t (reduce (context Γ) ρ) := by
  induction t with
  | var v =>
    simp only [eval]
    induction v with
    | here => rfl
    | there _ ih => exact ih ρ.1
  | unit => rfl
  | pair _ _ ih jh => exact congrArg₂ Prod.mk (ih ρ) (jh ρ)
  | fst _ ih => exact congrArg Prod.fst (ih ρ)
  | snd _ ih => exact congrArg Prod.snd (ih ρ)
  | letE t u ih jh =>
    simp only [eval]
    rw [← ih]
    exact jh (ρ, eval integer t ρ)
  | prim p t ih =>
    simp only [eval]
    rw [← ih]
    cases p with
    | lit => rfl
    | plus => exact BitVec.ofInt_add _ _
    | scale => exact BitVec.ofInt_mul _ _

theorem integer_compile (t : Term Op Γ a) (ρ : Val Int (context Γ)) :
    (wires a).symm (Circuit.execute (compile target t)
      (wires (context Γ) (reduce (context Γ) ρ))) = reduce a (eval integer t ρ) :=
  (execute_compile _ _).trans (reduce_eval _ _).symm

end Applications.Circuits.Affine
